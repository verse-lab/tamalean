module

public import Tamalean.Metatheory.Proof.Checker.RedundancyDeduction
public import Tamalean.Metatheory.NonRedundant.GroupSplit
import Tamalean.Metatheory.Proof.Invariants.KnowledgeAtom
import Tamalean.Metatheory.Proof.Sources.Deduction
import Tamalean.Metatheory.Normalized.FreshnessSound
import Tamalean.Metatheory.Normalized.Origination

/-!
# The product split: the criterion

Tamarin never solves the attacker's knowledge of a product or of an inverse as a goal.  When a
`KU` action of a product `t₁ * … * tₙ` appears, `insertAction`
(`Theory/Constraint/Solver/Reduction.hs`, the inverse's clause and the product's) adds the `KU`
action of every factor at an earlier node, and of an inverse's argument for an inverse; the
`KU` of a product or an inverse is never an open goal (`openGoals`, `Goals.hs`), and no `coerce`
concludes one (`illegalCoerce`, `Goals.hs`), "since the protocol is `*`-restricted".  These are
the normal-form conditions N2 and N4 of the CSF'12 paper on products and inverses, sound for the
models that pass the multiplication restriction, which normal deduction already asks of a model
over Diffie–Hellman (`multRestrictedB`).

Here the condition is stated for a group at symbols (`SymbolGroup`), on a ground trace:

    a step that logs `KU t`, for `t` headed by the group's operation or its inverse, comes after
    steps that log `KU u` for each atom `u` the split reads off `t`

(`GroupSplit.criterion`, with `SymbolGroup.splitAtoms`: the atoms of `t` whose coefficient in it
is not `0`).  On a normal form of Diffie–Hellman's exponents those are its factors, and an
inverse's argument when that is an atom: `KU(~x*~y*inv(~z))` needs `KU(~x)`, `KU(~y)` and
`KU(~z)` before it.

**Constructions keep it** (`need_of_step`): a step that builds a product or an inverse by the
attacker's construction rule reads the `KU` of its arguments, which were logged before it, with
their own atoms before them; an atom of the normal form of a product is an atom of a factor, or a
factor itself (the coefficient law, `SymbolGroup.splitAtoms_mul`), and so for an inverse.  A
construction at another symbol, `pub` and `gen_fresh` conclude no term headed by the group.  So
only a `coerce` can log a product's `KU` before its atoms', which the criterion's elimination
replaces (`RedundancyProductSplit.lean`).

The criterion reads only the steps' labels, in order (`criterion_of_labels`), a prefix keeps it
(`criterion_take`), and it is decidable on a concrete trace.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
  Tamalean.Engine.StandardRegistry
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn ku_mem_iff kuConcludedIn_iff)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace GroupSplit

/-! ## What a group of the split needs of a registry -/

/-- **What the product split needs of a group `G` of the registry's theory `D`**: the carrier's
coefficient law for it; an inverse, which is unary; a binary operation; both symbols of the
theory; and that a construction at another symbol of the theory, which normal deduction admits,
concludes no term headed by the group (Diffie–Hellman's at `exp`, `one` and `DH-neutral`). -/
structure Group (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : TheoryDeduction Sig)
    (G : SymbolGroup Sig.toGTermSignature) : Prop where
  law : G.CoeffLaw registry.theory.normTerm
  inv : ∃ i, G.inv = some i ∧ Sig.funArity i = 1 ∧ D.inT i = true
  op : Sig.funArity G.op = 2 ∧ D.inT G.op = true
  constructions : ∀ g, D.inT g = true → g ≠ G.op → G.inv ≠ some g →
    ∀ args : List Sig.GTerm, args.length = Sig.funArity g →
      (∀ a ∈ args, registry.theory.normTerm a = a) → D.normalApp g args = true →
      G.headedT (registry.theory.normTerm (.func g args)) = false

/-! ## The steps that keep the criterion -/

section Steps

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hr : NormalDeduction.Requirements registry)
  {G : SymbolGroup Sig.toGTermSignature}

include hr in
/-- A `KU` in the state a run reaches was logged by a step of the run. -/
theorem logged_of_mem {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {x : Sig.GTerm}
    (hx : GFact.KU x ∈ t.persistent) : ∃ a ∈ acc, GAction.KU x ∈ a.label := by
  obtain ⟨axioms, ps, thys, hs⟩ := hr.split
  obtain ⟨a, ha, hc⟩ := kuConcludedIn_iff.mp ((ku_mem_iff hacc).mp hx)
  have hmem := registry.rule_mem_of_mem ⟨_, hacc⟩ ha
  obtain ⟨p, hC, hA⟩ : ∃ p, a.lawfulRule.rule.conclusions = [.KU p] ∧
      a.lawfulRule.rule.actions = [.KU p] := by
    rcases ku_producer hs hmem hc with h | h | h | ⟨f, -, h⟩
    · rw [h]; exact ⟨_, rfl, rfl⟩
    · rw [h]; exact ⟨_, rfl, rfl⟩
    · rw [h]; exact ⟨_, rfl, rfl⟩
    · rw [h]; exact ⟨_, rfl, rfl⟩
  exact ⟨a, ha, ku_label_of_conclusion hC hA hc⟩

include hr in
/-- **A step keeps the criterion of one group** when it is no `coerce` of a term headed by the
group: after a run that meets it, what the step needs was logged by the run.  A construction at
the operation or the inverse reads the `KU` of its arguments, whose atoms the run logged before
them, and the atoms of the normal form of a product are the factors' (`splitAtoms_mul`); a
construction at another symbol of the theory concludes no term headed by the group (`Group`), nor
does one at a symbol outside the theory, whose root stays off the theory's layer; `pub` concludes
a public name, and `gen_fresh` a fresh one. -/
theorem need_of_step (hG : Group registry hr.deduction G) {acc : GDetailedTrace Sig}
    {ta ta' : GState Sig} (hacc : GSteps registry initialState acc ta) {st : GStep Sig}
    (hst : GTransition registry ta st ta') (hK : KUBefore (need G) acc)
    (hnd : NormalApplication hr.deduction st)
    (hco : st.lawfulRule = AttackerRules.coerce Sig →
      G.headedT (st.theory.normTerm (st.valuation ⟨0⟩)) = false) :
    ∀ e, need G st e → ∃ a ∈ acc, GAction.KU e ∈ a.label := by
  obtain ⟨axioms, ps, thys, hs⟩ := hr.split
  have hth : st.theory = registry.theory := hst.theory_eq
  have hmem := hst.rule_mem
  intro e ⟨t, ht, he⟩
  have hc := ku_label_conclusion hs hmem ht
  have hhead : G.headedT t = true := (SymbolGroup.mem_splitAtoms.mp he).1
  -- what the run logged of a premise `KU x` of the step, and of its atoms
  have premise : ∀ x, GFact.KU x ∈ st.premise → x = e ∨ e ∈ G.splitAtoms x →
      ∃ a ∈ acc, GAction.KU e ∈ a.label := by
    intro x hx hxe
    obtain ⟨a, ha, hla⟩ := logged_of_mem hr hacc (hst.persistent_premise hx rfl)
    rcases hxe with rfl | hxe
    · exact ⟨a, ha, hla⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨m, hm, -, hlb⟩ := KUBefore.iff_index.mp hK k hk e ⟨x, hla, hxe⟩
      exact ⟨_, List.getElem_mem hm, hlb⟩
  rcases ku_producer hs hmem hc with hco' | hp | hgf | ⟨g, hgd, hr'⟩
  · -- a `coerce` of a term headed by the group is excluded
    rw [coerce_mem_conclusion hco', GFact.KU.injEq] at hc
    have := hco hco'
    rw [← coerceTerm, ← hc] at this
    rw [this] at hhead
    cases hhead
  · -- `pub`: a public name
    exfalso
    have := AttackerRules.pub_concludes_const (dt := [st]) (p := 0) (by simp) hp hc hst.side
    rcases t with e | _ | c | ⟨_, _⟩
    · exact e.elim
    · simp [GTerm.IsConst] at this
    · simp [SymbolGroup.headedT] at hhead
    · simp [GTerm.IsConst] at this
  · -- `gen_fresh`: a fresh name
    exfalso
    have hFr := AttackerRules.genFresh_consumes_fresh (dt := [st]) (p := 0) (by simp) hgf hc
    have hFrs : GFact.Fr t ∈ ta := hst.premise_avail _ (Multiset.mem_of_mem_filter hFr)
    have := reachable_Fr_isFresh registry hr.normal.payload (dt := acc) (i := acc.length)
      (by rwa [List.take_length]) hFrs
    rcases t with e | n | _ | ⟨_, _⟩
    · exact e.elim
    · simp [SymbolGroup.headedT] at hhead
    · simp [GTerm.IsFresh] at this
    · simp [GTerm.IsFresh] at this
  · -- a construction at `g`
    rw [construction_mem_conclusion hr', hth, GFact.KU.injEq] at hc
    subst hc
    obtain ⟨i, hi, hia, hiT⟩ := hG.inv
    by_cases hop : g = G.op
    · subst hop
      have hargs : constructionArgs st.valuation G.op = [st.valuation ⟨0⟩, st.valuation ⟨1⟩] := by
        simp [constructionArgs, hG.op.1, List.range_succ]
      rw [hargs] at he
      rcases SymbolGroup.splitAtoms_mul hG.law hi he with h | h
      · refine premise _ ?_ h.symm
        have := construction_mem_premise hr' (k := 0) (by rw [hG.op.1]; omega)
        rwa [hth] at this
      · refine premise _ ?_ h.symm
        have := construction_mem_premise hr' (k := 1) (by rw [hG.op.1]; omega)
        rwa [hth] at this
    by_cases hinv : g = i
    · subst hinv
      have hargs : constructionArgs st.valuation g = [st.valuation ⟨0⟩] := by
        simp [constructionArgs, hia, List.range_succ]
      rw [hargs] at he
      have h := SymbolGroup.splitAtoms_inv hG.law hi he
      refine premise _ ?_ h.symm
      have := construction_mem_premise hr' (k := 0) (by rw [hia]; omega)
      rwa [hth] at this
    exfalso
    have hidem := registry.theory.normTerm_idempotent
    have hcongr : registry.theory.normTerm (.func g (constructionArgs st.valuation g)) =
        registry.theory.normTerm
          (.func g ((constructionArgs st.valuation g).map registry.theory.normTerm)) :=
      (registry.theory.normFunc_congr g _ _ (by simp [hidem])).symm
    cases hgT : hr.deduction.inT g with
    | true =>
        have hna := hnd g hgT hr'
        rw [hth] at hna
        have := hG.constructions g hgT hop (fun h => hinv (Option.some.inj (h.symm.trans hi)))
          _ (by simp [constructionArgs]) (fun a ha => by
            obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
            exact hidem b) hna
        rw [← hcongr, hhead] at this
        cases this
    | false =>
        -- outside the theory: the root stays off the theory's layer, which has the group's
        have hoff := (hr.roots g hgd hgT (constructionArgs st.valuation g)).1
        generalize hu : registry.theory.normTerm (.func g (constructionArgs st.valuation g)) = u
          at hoff hhead
        match u, hhead with
        | .func f [_, _], hh =>
            simp only [SymbolGroup.headedT, decide_eq_true_eq] at hh
            subst hh
            simp [onLayer, hG.op.2] at hoff
        | .func f [_], hh =>
            simp only [SymbolGroup.headedT, decide_eq_true_eq] at hh
            rw [hi, Option.some.injEq] at hh
            subst hh
            simp [onLayer, hiT] at hoff

end Steps

end GroupSplit

end Tamalean.Metatheory
