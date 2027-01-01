module

public import Tamalean.Metatheory.Search.Invariant.Replacements
import Tamalean.Metatheory.Search.Invariant.Respelled
import Tamalean.Metatheory.Search.Invariant.Opened
import Tamalean.Metatheory.Proof.Checker.SubstituteSound
import Tamalean.Metatheory.Proof.Checker.DefVariantsSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
import Tamalean.Metatheory.Normalized.ConstraintNormalSound

/-!
# The record of an opened existential stands for an instance

An opening records the existential it opens (`Constraint.solved`), and the check reads an
existential as opened where the context has the record (`openedIn`), as Tamarin keeps an
existential it has opened among the solved formulas of the constraint system and never opens it
again (`insertFormula`, case S_∃, `Theory/Constraint/Solver/Reduction.hs`).  The record names no
instance; what the completeness proofs read of it is an invariant of the contexts the checker
reaches (`solvedInv`): the existential holds under every valuation that realizes the context's
formulas less nested than it and its sort conditions (`SolvedBy`), what the opening's instance and
the witness's sort give.

* an opening puts the record behind the instance it adds (`Decompositions.lean`, the piece
  `Piece.solved`, `solvedBy_openMsg`, `solvedBy_openSlot`, `solvedBy_openAtoms`); no other piece
  writes one, and a case of a graph source leaves a leaf's records behind;
* a substitution rewrites the record as it rewrites the existential: under a valuation of the
  defining equation every constraint means what its substitute means
  (`Constraint.substitute_holds`); where it drops the definition, a solution of the rest with `?x`
  given the value of `t` realizes the context, and no remaining record reads `?x`;
* a replacement drops positive equations and sort conditions that what it keeps and adds implies
  (`ReplaceFits.solves`, `ReplaceFits.sortsKept`);
* a constraint in normal form means what the constraint means (`Constraint.holds_toNormal`).

So it holds at every context the checker reaches from a seed without records
(`Reached.holds_solvedInv`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The invariant**: a record of an opened existential is good where the existential is one
(nested at least once) that the context says (`SolvedBy`).  It constrains records. -/
def solvedInv (registry : GRuleRegistry Sig) [RegistryCarrier registry] : LocalInv Sig where
  Good C c := ∀ φ, c = .solved φ → 0 < φ.nesting ∧ SolvedBy registry C φ
  mono h hC φ hc := ⟨(h φ hc).1, (h φ hc).2.mono hC⟩
  cats k := k == .solved
  off {_ c} h φ hc := by subst hc; simp [Constraint.cat] at h

/-- **A record of a context that keeps the invariant says its existential.** -/
theorem solvedBy_of_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry] {C : Ctx Sig}
    (h : (solvedInv registry).Holds C) {φ : NNFFormula Sig} (hc : Constraint.solved φ ∈ C) :
    0 < φ.nesting ∧ SolvedBy registry C φ :=
  h _ hc φ rfl

/-- A context without records keeps the invariant. -/
theorem solvedInv_of_noSolved {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (h : ∀ c ∈ ctx, c.isSolved = false) : (solvedInv registry).Holds ctx :=
  fun c hc φ he => by
    have := h c hc
    rw [he] at this
    cases this

/-! ## Pieces -/

/-- **Every piece keeps the invariant**: the record an opening adds says its existential by the
piece's own data (`Piece.Fits`), a case of a graph source brings no record, and every other piece
writes none. -/
theorem solved_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) :
    ∀ p : Piece Sig, p.Keeps registry sources (solvedInv registry) := by
  intro p
  cases p
  case solved φ =>
    rintro _ _ _ ⟨-, hn, hs⟩ _ _ _ d hd ψ rfl
    simp only [Piece.denote, List.mem_singleton, Constraint.solved.injEq] at hd
    subst hd
    exact ⟨hn, hs⟩
  case imported g n u leaf =>
    rintro _ _ _ _ _ _ _ d hd ψ rfl
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hd
    have := (GraphSource.mem_kept.mp hc).2.2
    cases c <;> simp_all [GraphSource.renameAt, Constraint.rename, Constraint.isSolved]
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-! ## The substitution of a definition -/

/-- A record is the substitute of a record of the existential before the substitution. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.substitute_eq_solved
    {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern} {c : Constraint Sig}
    {φ' : NNFFormula Sig} (h : c.substitute T x t = .solved φ') :
    ∃ φ, c = .solved φ ∧ φ' = substFormula x t φ := by
  cases c with
  | solved φ =>
      simp only [Constraint.substitute, Constraint.solved.injEq] at h
      exact ⟨φ, rfl, h.symm⟩
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.substitute] at h
      split at h <;> cases h
  | _ => simp [Constraint.substitute] at h

/-- The substitution keeps the nesting of a formula. -/
theorem nesting_substFormula (x : TermMetaId) (t : Sig.GTermPattern) (φ : NNFFormula Sig) :
    (substFormula x t φ).nesting = φ.nesting := by
  unfold substFormula
  split
  · rfl
  · split
    · exact NNFFormula.nesting_subst _ _ _
    · rfl

/-- The renaming of a slot keeps the nesting of a formula. -/
theorem nesting_renameSlotFormula (s t : TimeMetaId) (φ : NNFFormula Sig) :
    (renameSlotFormula s t φ).nesting = φ.nesting := by
  unfold renameSlotFormula
  split
  · exact NNFFormula.nesting_subst _ _ _
  · rfl

/-- **Dropping the equation of two slots keeps the invariant**: a solution of the rest, with the
renamed slot given the time point of the other, realizes the context, and a record that does not
name the renamed slot says what it said. -/
theorem solved_dropSlot (registry : GRuleRegistry Sig) [RegistryCarrier registry] {C : Ctx Sig}
    {s t : TimeMetaId} (hf : SlotDropFits s t C) (h : (solvedInv registry).Holds C) :
    (solvedInv registry).Holds (C.filter fun c => !isSlotEquation s t c) := fun c hc φ hφ => by
  subst hφ
  have hcC := (List.mem_filter.mp hc).1
  have htc := hf _ hcC (by simp [isSlotEquation])
  obtain ⟨hn, hs⟩ := h _ hcC φ rfl
  refine ⟨hn, fun dt tv iv hf' hs' => ?_⟩
  -- a solution of the rest, with `t` given the time point of `s`, realizes the context
  have hφ := hs dt tv (fun u => iv (slotTo s t u)) (fun ψ hψ hψn => by
      cases hse : isSlotEquation s t (.formula ψ)
      · exact (Constraint.holds_slotTo_of_not_mentions (π := fun _ _ => none) registry dt
          (hf _ hψ hse) tv iv).mpr (hf' ψ (List.mem_filter.mpr ⟨hψ, by simp [hse]⟩) hψn)
      · exact isSlotEquation_holds_slotTo (π := fun _ _ => none) registry dt hse tv iv)
    fun d hd => hs' d (List.mem_filter.mpr ⟨hd, by simp [isSlotEquation]⟩)
  exact (Constraint.holds_slotTo_of_not_mentions (π := fun _ _ => none) registry dt htc tv iv).mp
    hφ

/-- **The substitution keeps the invariant**, for every carrier: under a valuation that realizes
the defining equation, which the case has (as the context recorded it, or stated in front), every
formula and sort condition of the context means what its substitute means, and so does the
record. -/
theorem solved_rewrites (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : (solvedInv registry).Rewrites registry where
  substitute {ctx x t X} hf h := by
    intro c hc φ' hφ'
    subst hφ'
    rcases List.mem_append.mp hc with hc | hc
    · rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases hc
      · simp [Constraint.eqTerm] at hc
    obtain ⟨c₀, hc₀, he⟩ := List.mem_map.mp hc
    obtain ⟨φ, rfl, rfl⟩ := Constraint.substitute_eq_solved he
    obtain ⟨hn, hs⟩ := h _ hc₀ φ rfl
    refine ⟨by rw [nesting_substFormula]; exact hn, fun dt tv iv hf' hs' => ?_⟩
    rw [nesting_substFormula] at hf'
    set C' := X ++ ctx.map (Constraint.substitute registry.theory x t)
    have hmem : ∀ d ∈ ctx, d.substitute registry.theory x t ∈ C' := fun d hd =>
      List.mem_append_right _ (List.mem_map_of_mem hd)
    -- the defining equation holds
    have hdef : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x) := by
      have hself := Constraint.substitute_definition registry.theory x t
      rcases hf.2 with ⟨hm | hm, rfl⟩ | ⟨-, rfl⟩
      · have := hf' _ (by have := hmem _ hm; rwa [hself.1] at this) (by
          simp [NNFFormula.nesting]; exact hn)
        exact ((eqTerm_holds_iff (π := fun _ _ => none) registry dt tv iv _ _).mp this).symm
      · have := hf' _ (by have := hmem _ hm; rwa [hself.2] at this) (by
          simp [NNFFormula.nesting]; exact hn)
        exact (eqTerm_holds_iff (π := fun _ _ => none) registry dt tv iv _ _).mp this
      · have := hf' _ (List.mem_append_left _ List.mem_cons_self) (by
          simp [NNFFormula.nesting]; exact hn)
        exact ((eqTerm_holds_iff (π := fun _ _ => none) registry dt tv iv _ _).mp this).symm
    have hφ := hs dt tv iv (fun ψ hψ hψn => by
        have := hf' (substFormula x t ψ) (hmem _ hψ) (by rw [nesting_substFormula]; exact hψn)
        exact (Constraint.substitute_holds (π := fun _ _ => none) registry dt hdef iv
          (.formula ψ)).mp this)
      fun d hd => by
        have := hs' (d.subst (substAt x t)) (hmem _ hd)
        exact (Constraint.substitute_holds (π := fun _ _ => none) registry dt hdef iv
          (.termCondition d)).mp this
    exact (Constraint.substitute_holds (π := fun _ _ => none) registry dt hdef iv
      (.solved φ)).mpr hφ
  renameSlot {ctx s t} he h := by
    intro c hc φ' hφ'
    subst hφ'
    obtain ⟨c₀, hc₀, he₀⟩ := List.mem_map.mp hc
    obtain ⟨φ, rfl, rfl⟩ := slotMap_eq_solved he₀
    obtain ⟨hn, hs⟩ := h _ hc₀ φ rfl
    refine ⟨by rw [nesting_renameSlotFormula]; exact hn, fun dt tv iv hf' hs' => ?_⟩
    rw [nesting_renameSlotFormula] at hf'
    -- the equation of `s` and `t`, which the renaming keeps, holds
    obtain ⟨e, hee, hse⟩ := List.any_eq_true.mp he
    have hiv : iv s = iv t := by
      have hkeep : slotMap s t e = e := by simp [slotMap_eq, hse]
      have hm : e ∈ ctx.map (slotMap s t) := hkeep ▸ List.mem_map_of_mem hee
      refine iv_eq_of_isSlotEquation (π := fun _ _ => none) (tv := tv) registry dt hse ?_
      simp only [isSlotEquation, Bool.or_eq_true, decide_eq_true_eq] at hse
      rcases hse with rfl | rfl <;>
        exact hf' _ hm (by simp [NNFFormula.nesting]; exact hn)
    -- there each formula and sort condition of the context means what its renaming means
    have hφ := hs dt tv iv (fun ψ hψ hψn => by
        have hm := List.mem_map_of_mem (f := slotMap s t) hψ
        rcases slotMap_formula s t ψ with h' | h' <;> rw [h'] at hm
        · exact hf' ψ hm hψn
        · exact (renameSlotFormula_evalT registry.theory dt hiv ψ).mp
            (hf' _ hm (by rw [nesting_renameSlotFormula]; exact hψn)))
      fun d hd => by
        have hm := List.mem_map_of_mem (f := slotMap s t) hd
        rw [slotMap_termCondition] at hm
        exact hs' d hm
    exact (renameSlotFormula_evalT registry.theory dt hiv φ).mpr hφ
  drop {C x t} hf h := fun c hc φ hφ => by
    subst hφ
    obtain ⟨hcC, hne⟩ := List.mem_filter.mp hc
    have hxc : x ∉ (Constraint.solved φ).termMetas := hf.2 _ hcC (by simpa using hne)
    obtain ⟨hn, hs⟩ := h _ hcC φ rfl
    refine ⟨hn, fun dt tv iv hf' hs' => ?_⟩
    -- a solution of the rest, with `?x` given the value of `t`, realizes the context
    have hagree : ∀ d ∈ C, isSubstEquation x t d = false → ∀ m ∈ d.termMetas,
        Function.update tv x (t.eval tv) m = tv m :=
      fun d hd hne m hm => Function.update_of_ne (fun he => hf.2 d hd hne (by rw [← he]; exact hm)) _ _
    have hφ := hs dt (Function.update tv x (t.eval tv)) iv (fun ψ hψ hψn => by
        cases hse : isSubstEquation x t (.formula ψ)
        · exact (Constraint.holds_congr (π := fun _ _ => none) registry dt iv (.formula ψ)
            (hagree _ hψ hse)).mpr (hf' ψ (List.mem_filter.mpr ⟨hψ, by simp [hse]⟩) hψn)
        · exact isSubstEquation_holds (π := fun _ _ => none) registry dt hf.1 hse tv iv)
      fun d hd => by
        have hse : isSubstEquation x t (.termCondition d) = false := by
          simp [isSubstEquation, Constraint.eqTerm]
        exact (Constraint.holds_congr (π := fun _ _ => none) registry dt iv (.termCondition d)
          (hagree _ hd hse)).mpr (hs' d (List.mem_filter.mpr ⟨hd, by simp [hse]⟩))
    exact (Constraint.holds_congr (π := fun _ _ => none) (tv₁ := Function.update tv x (t.eval tv))
      (tv₂ := tv) registry dt iv (.solved φ) fun m hm => Function.update_of_ne (fun he => hxc (by rw [← he]; exact hm)) _ _).mp hφ
  dropSlot hf h := solved_dropSlot registry hf h

/-! ## The replacements -/

/-- **Every replacement keeps the invariant**: it adds no record; a record it keeps says its
existential where what it keeps and adds holds, which implies the positive equations
(`ReplaceFits.solves`) and the sort conditions (`ReplaceFits.sortsKept`) it drops. -/
theorem solved_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (solvedInv registry).Replaces registry := ⟨fun {ctx X keep} hf h c hc φ hcφ => by
  subst hcφ
  rcases List.mem_append.mp hc with hc | hc
  · rcases hf.added _ hc with h' | h' | h' <;> simp [Constraint.cat] at h'
  obtain ⟨hc, -⟩ := List.mem_filter.mp hc
  obtain ⟨hn, hs⟩ := h _ hc φ rfl
  refine ⟨hn, fun dt tv iv hf' hs' => hs dt tv iv (fun ψ hψ hψn => ?_) fun d hd => ?_⟩
  · cases hk : keep (.formula ψ)
    · obtain ⟨a, b, he⟩ := hf.positive _ hψ hk (by
        rcases hf.dropped _ hψ hk with h' | h'
        · exact h'
        · cases ψ <;> simp [Constraint.cat] at h'
          rename_i b a
          cases a <;> simp at h')
      simp only [Constraint.formula.injEq] at he
      subst he
      have := hf.solves tv (fun a' b' hab => by
        have := hf' _ hab (by simp [NNFFormula.nesting]; exact hn)
        exact (eqTerm_holds_iff (π := fun _ _ => none) registry dt tv iv a' b').mp this) a b hψ
      exact (eqTerm_holds_iff (π := fun _ _ => none) registry dt tv iv a b).mpr this
    · exact hf' ψ (List.mem_append_right _ (List.mem_filter.mpr ⟨hψ, hk⟩)) hψn
  · cases hk : keep (.termCondition d)
    · obtain ⟨q, hq, hv⟩ := hf.sortsKept d hd hk
      have hsol : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ X ++ ctx.filter keep →
          a.evalT registry.theory tv = b.evalT registry.theory tv := fun a b hab =>
        (eqTerm_holds_iff (π := fun _ _ => none) registry dt tv iv a b).mp
          (hf' _ hab (by simp [NNFFormula.nesting]; exact hn))
      exact (sortOn_evalT registry.theory d (hv tv hsol).symm).mp (hs' _ hq)
    · exact hs' d (List.mem_append_right _ (List.mem_filter.mpr ⟨hd, hk⟩))⟩

/-! ## Constraints written in normal form -/

/-- A respelled record is a record of the existential, as it is or in normal form. -/
theorem respell_solved_of {T : GTheory Sig} {c c' : Constraint Sig}
    (h : c' = c ∨ c' = c.toNormal T) {φ' : NNFFormula Sig} (hc : c' = .solved φ') :
    ∃ φ, c = .solved φ ∧ (φ' = φ ∨ φ' = φ.toNormal T []) := by
  rcases h with rfl | rfl
  · exact ⟨φ', hc, .inl rfl⟩
  · rcases Constraint.toNormal_cases T c with
      he | ⟨φ, rfl, he⟩ | ⟨e, rfl, he⟩ | ⟨s, n, rfl, he⟩ | ⟨φ, rfl, he⟩
    · exact ⟨φ', he ▸ hc, .inl rfl⟩
    · rw [he] at hc; cases hc
    · rw [he] at hc; cases hc
    · rw [he] at hc; cases hc
    · rw [he] at hc
      simp only [Constraint.solved.injEq] at hc
      exact ⟨φ, rfl, .inr hc.symm⟩

/-- **The invariant is kept respelled**: every formula and sort condition of the context respelled
means what it meant, and so does the record. -/
theorem solved_respells (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (solvedInv registry).Respells registry.theory :=
  ⟨fun {C C'} hC h c' hc' φ' hφ' => by
    obtain ⟨c, hc, hr⟩ := hC.bwd c' hc'
    obtain ⟨φ, rfl, hφφ⟩ := respell_solved_of hr hφ'
    obtain ⟨hn, hs⟩ := h _ hc φ rfl
    have hnest : φ'.nesting = φ.nesting := by
      rcases hφφ with rfl | rfl
      · rfl
      · exact NNFFormula.nesting_toNormal _ _ _
    refine ⟨hnest ▸ hn, fun dt tv iv hf' hs' => ?_⟩
    have hφ := hs dt tv iv (fun ψ hψ hψn => by
        obtain ⟨d', hd', he⟩ := hC.fwd _ hψ
        rcases respell_formula he rfl with rfl | rfl
        · exact hf' ψ hd' (hnest ▸ hψn)
        · exact (NNFFormula.evalT_toNormal _ _ ψ [] tv iv).mp
            (hf' _ hd' (by rw [NNFFormula.nesting_toNormal, hnest]; exact hψn)))
      fun d hd => by
        obtain ⟨d', hd', he⟩ := hC.fwd _ hd
        rcases he with rfl | rfl
        · exact hs' d hd'
        · rcases Constraint.toNormal_cases registry.theory (.termCondition d) with
            he' | ⟨_, he', -⟩ | ⟨e, he', he''⟩ | ⟨_, _, he', -⟩ | ⟨_, he', -⟩
          · rw [he'] at hd'; exact hs' d hd'
          · cases he'
          · cases he'
            rw [he''] at hd'
            exact (Constraint.holds_toNormal (π := fun _ _ => none) registry dt tv iv
              (.termCondition d)).mp (by rw [he'']; exact hs' _ hd')
          · cases he'
          · cases he'
    rcases hφφ with rfl | rfl
    · exact hφ
    · exact (NNFFormula.evalT_toNormal _ _ φ [] tv iv).mpr hφ⟩

/-! ## Every context the checker reaches -/

/-- **A case of a premise source keeps the invariant**: it brings no record, and its context's
records say what they said. -/
theorem PremiseImported.holds_solvedInv {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : PremiseImported registry sources next ctx c) (hI : (solvedInv registry).Holds ctx) :
    (solvedInv registry).Holds c.2 := by
  obtain ⟨g, -, n, t, l, u, cs, leaf, -, -, -, -, -, rfl⟩ := h
  refine (solvedInv registry).holds_append hI fun d hd φ hφ => ?_
  subst hφ
  obtain ⟨d₀, hd₀, he⟩ := List.mem_map.mp hd
  have hs : d₀.isSolved = false := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd₀
    have := (GraphSource.mem_kept.mp hc).2.2
    cases c <;> simp_all [GraphSource.renameAt, Constraint.rename, Constraint.isSolved]
  rcases Constraint.toNormal_cases registry.theory d₀ with
    he' | ⟨_, rfl, he'⟩ | ⟨_, rfl, he'⟩ | ⟨_, _, rfl, he'⟩ | ⟨_, rfl, he'⟩
  · rw [he'] at he; subst he; cases hs
  · rw [he'] at he; cases he
  · rw [he'] at he; cases he
  · rw [he'] at he; cases he
  · cases hs

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Every context the checker reaches from a seed without records keeps the invariant**, where
the tables of variants have their laws, over every carrier. -/
theorem Reached.holds_solvedInv {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} (ht : TableLaws registry)
    (hseed : ∀ c ∈ ctx₀, c.isSolved = false) (h : Reached registry D ctx₀ ctx) :
    (solvedInv registry).Holds ctx :=
  h.holdsP ht (solved_keeps registry D.graphSources) (solved_rewrites registry)
    (solved_replaces registry) (LocalInv.Marks.of_cats rfl) (solved_respells registry)
    (fun hp hI => hp.holds_solvedInv hI) (solvedInv_of_noSolved hseed)

end Tamalean.Engine.Refutation.Search
