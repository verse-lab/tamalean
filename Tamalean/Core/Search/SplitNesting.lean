module

public import Tamalean.Core.Search.GroundProgress

/-!
# Equations whose left-hand sides nest no symbol with a table

A recorded split of `l = r` by the table of a ground rule `f(p₁, …, pₙ) → c` lists equations
`aᵢ = pᵢ θ` between the side's arguments and the rule's argument patterns (`variantBranch`).  Where
an argument pattern has an application of a symbol with a table of its own, such an equation can
again be one the path splits by a table, and the analysis of a leaf can go round through the
records.  The model's equations decide whether that can happen (`GroundRules.nestsTabled`): a
ground rule's table is the rule's (`GroundHeads.ruleHead`, `find?_ruleVariants`), whose cases'
argument patterns are the rule's own and bare metavariables.  So a model whose equations nest no
symbol with a table has tables whose argument patterns avoid every such symbol, the ground heads
among them (`GroundHeads.argsAvoid_of_not_nests`).  The frontend decides the test for every model
with ground equations it reads and emits the fact (`registry_nestsTabled`).  A model whose
equations nest keeps the narrowed residual case `GroundResidual.split`; nothing else changes.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **The carrier has a table of variants for the symbol**, at some arity. -/
@[expose] def _root_.Tamalean.Core.GTheory.tabled (T : GTheory Sig) (g : Sig.FunSym) : Bool :=
  T.variants.any fun V => decide (V.sym = g)

/-- **A left-hand side of the equations puts a symbol with a table of its own below its root**:
some rule's argument patterns do not avoid the symbols the carrier has a table for
(`patAvoidsList`). -/
@[expose] def _root_.Tamalean.Core.GroundRules.nestsTabled (G : GroundRules Sig.toGTermSignature)
    (T : GTheory Sig) : Bool :=
  G.rules.any fun r => !patAvoidsList T.tabled r.args

/-- **No argument pattern of a case of the table has an application of one of `heads`.** -/
@[expose] def _root_.Tamalean.Core.SymbolVariants.argsAvoid {TSig : GTermSignature}
    (heads : TSig.FunSym → Bool) (V : SymbolVariants TSig) : Bool :=
  V.cases.all fun c => patAvoidsList heads c.args

/-- Bare metavariables avoid every head. -/
theorem patAvoidsList_metaVars {TSig : GTermSignature} (heads : TSig.FunSym → Bool) :
    ∀ l : List Nat, patAvoidsList heads (l.map fun i => (.metaVar ⟨i⟩ : GTermPattern TSig)) = true
  | [] => rfl
  | _ :: l => by simp [patAvoidsList, patAvoids, patAvoidsList_metaVars heads l]

/-- **A rule's table avoids the heads its argument patterns avoid**: its rule's case has the
rule's argument patterns, and its identity case bare metavariables. -/
theorem ruleVariants_argsAvoid {TSig : GTermSignature} {heads : TSig.FunSym → Bool}
    {r : GRewriteRule TSig} (h : patAvoidsList heads r.args = true) :
    (GroundRules.ruleVariants r).argsAvoid heads = true := by
  simp only [SymbolVariants.argsAvoid, GroundRules.ruleVariants, List.all_cons, List.all_nil,
    Bool.and_true, h, Bool.true_and]
  exact patAvoidsList_metaVars heads _

mutual

/-- Avoiding more heads avoids fewer. -/
theorem patAvoids_mono {TSig : GTermSignature} {heads heads' : TSig.FunSym → Bool}
    (h : ∀ g, heads' g = true → heads g = true) :
    ∀ p : GTermPattern TSig, patAvoids heads p = true → patAvoids heads' p = true
  | .metaVar _, _ | .fresh _, _ | .const _, _ => rfl
  | .func f ps, hp => by
      simp only [patAvoids, Bool.and_eq_true, Bool.not_eq_true'] at hp ⊢
      refine ⟨?_, patAvoidsList_mono h ps hp.2⟩
      cases hf : heads' f
      · rfl
      · rw [h f hf] at hp; exact hp.1

/-- `patAvoids_mono`, argument by argument. -/
theorem patAvoidsList_mono {TSig : GTermSignature} {heads heads' : TSig.FunSym → Bool}
    (h : ∀ g, heads' g = true → heads g = true) :
    ∀ ps : List (GTermPattern TSig), patAvoidsList heads ps = true →
      patAvoidsList heads' ps = true
  | [], _ => rfl
  | p :: ps, hp => by
      simp only [patAvoidsList, Bool.and_eq_true] at hp ⊢
      exact ⟨patAvoids_mono h p hp.1, patAvoidsList_mono h ps hp.2⟩

end

/-- **Over a carrier with ground equations over a base, a ground rule's head has a table**: the
rule's (`GroundHeads.ruleHead`). -/
theorem GroundHeads.tabled_of_hasRule {T : GTheory Sig} {G : GroundRules Sig.toGTermSignature}
    {B : Sig.FunSym → Bool} (hG : GroundHeads T G B) {g : Sig.FunSym} (h : G.hasRule g = true) :
    T.tabled g = true := by
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ G.rules, r.head = g := by
    unfold GroundRules.hasRule GroundRules.ruleFor at h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
    exact ⟨r, List.mem_of_find?_eq_some hr, by simpa using List.find?_some hr⟩
  have hv := (hG.ruleHead r hr).2.2
  unfold variantsOf at hv
  have hmem := List.mem_of_find?_eq_some hv
  exact List.any_eq_true.mpr ⟨_, hmem, by simp [GroundRules.ruleVariants]⟩

/-- **Equations that nest no symbol with a table give the ground heads' tables argument patterns
that avoid every symbol with a table**, the ground heads among them: a ground rule's table is its
rule's (`GroundHeads.ruleHead`). -/
theorem GroundHeads.argsAvoid_of_not_nests {T : GTheory Sig}
    {G : GroundRules Sig.toGTermSignature} {B : Sig.FunSym → Bool} (hG : GroundHeads T G B)
    (h : G.nestsTabled T = false) {r : GRewriteRule Sig.toGTermSignature} (hr : r ∈ G.rules)
    {V : SymbolVariants Sig.toGTermSignature}
    (hV : variantsOf T r.head r.args.length = some V) :
    V.argsAvoid T.tabled = true ∧ V.argsAvoid G.hasRule = true := by
  rw [(hG.ruleHead r hr).2.2] at hV
  cases hV
  have hargs : patAvoidsList T.tabled r.args = true := by
    simpa using List.any_eq_false.mp h r hr
  exact ⟨ruleVariants_argsAvoid hargs,
    ruleVariants_argsAvoid (patAvoidsList_mono (fun _ hg => hG.tabled_of_hasRule hg) _ hargs)⟩

end Tamalean.Core.Refutation.Search
