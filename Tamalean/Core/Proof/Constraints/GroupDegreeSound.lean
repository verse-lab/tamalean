module

public import Tamalean.Engine.Proof.Constraints.GroupDegree
public import Tamalean.Core.Proof.Constraints.SortedClashSound

/-!
# The degree of a group term, read off its pattern: the proofs

The degree that `patDegree` reads off a pattern is, modulo the group's modulus, the degree of the
pattern's normal forms, by the carrier's degree law of the group (`patDegree_sound`), where every
leaf it takes for an atom has a normal form that is a name, or an application of a symbol outside
the group (`DegreeAtom`).  A metavariable the context pins to a name normalizes to one, a name to
itself, and an application at an argument-wise symbol to an application of that symbol
(`groupAtom_degreeAtom_of_atoms`).  So a term whose degree the group's modulus does not divide is
never the unit, of degree `0` (`unitApart_sound`).  The code is in `GroupDegree.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- The kind of atoms a degree counts: all of them (`none`), or those with the head `g`. -/
def kindOf : Option Sig.FunSym → Sig.GTerm → Bool
  | none => fun _ => true
  | some g => fun t => match t with
    | .func f _ => decide (f = g)
    | _ => false

/-- **What `patDegree` takes an atom for, semantically**, under `tv`: an application of a symbol
outside the group whose instance normalizes to an application of that symbol, or a pattern that
is no application whose instance normalizes to a name. -/
def DegreeAtom (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature) (tv : Sig.TermValuation) :
    Sig.GTermPattern → Prop
  | .func f args => f ≠ G.op ∧ G.inv ≠ some f ∧ f ≠ G.unit ∧
      ∃ bs, T.normTerm ((GTermPattern.func f args).eval tv) = .func f bs
  | p => (T.normTerm (p.eval tv)).IsFresh ∨ (T.normTerm (p.eval tv)).IsConst

/-- The degree of an application of a symbol outside the group: `1` if it is of the kind. -/
theorem degree_func_other (G : SymbolGroup Sig.toGTermSignature) (q : Sig.GTerm → Bool)
    {f : Sig.FunSym} (h₁ : f ≠ G.op) (h₂ : G.inv ≠ some f) (h₃ : f ≠ G.unit)
    (bs : List Sig.GTerm) : G.degree q (.func f bs) = bif q (.func f bs) then 1 else 0 := by
  match bs with
  | [a, b] => simp [SymbolGroup.degree, h₁]
  | [a] => simp [SymbolGroup.degree, h₂]
  | [] => simp [SymbolGroup.degree, h₃]
  | _ :: _ :: _ :: _ => simp [SymbolGroup.degree]

/-- The degree of a name: `1` if it is of the kind. -/
theorem degree_name (G : SymbolGroup Sig.toGTermSignature) (q : Sig.GTerm → Bool) {t : Sig.GTerm}
    (ht : t.IsFresh ∨ t.IsConst) : G.degree q t = bif q t then 1 else 0 := by
  rcases t with _ | _ | _
  · rfl
  · rfl
  · rcases ht with h | h <;> exact h.elim

/-- A name has no head. -/
theorem kindOf_some_name {g : Sig.FunSym} {t : Sig.GTerm} (ht : t.IsFresh ∨ t.IsConst) :
    kindOf (some g) t = false := by
  rcases t with _ | _ | _
  · rfl
  · rfl
  · rcases ht with h | h <;> exact h.elim

/-- **A leaf's degree**: where `patDegree.leaf` reads a number off an atom, it is the degree of the
atom's normal form. -/
theorem patDegree_leaf_sound (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature)
    {atom : Sig.GTermPattern → Bool} {tv : Sig.TermValuation}
    (hatom : ∀ p, atom p = true → DegreeAtom T G tv p) {k : Option Sig.FunSym}
    {p : Sig.GTermPattern} {d : Int} (h : patDegree.leaf atom k p = some d) :
    G.degree (kindOf k) (T.normTerm (p.eval tv)) = d := by
  unfold patDegree.leaf at h
  split at h
  · cases h
  rename_i ha
  have hat := hatom p (by simpa using ha)
  cases p with
  | func f args =>
      obtain ⟨h₁, h₂, h₃, bs, hbs⟩ := hat
      rw [hbs, degree_func_other G _ h₁ h₂ h₃]
      cases k with
      | none => simp at h; simp [kindOf, ← h]
      | some g =>
          simp only [Option.some.injEq] at h
          by_cases hfg : f = g <;> simp [kindOf, hfg, ← h]
  | metaVar _ | fresh _ | const _ =>
      simp only [DegreeAtom] at hat
      rw [degree_name G _ hat]
      cases k with
      | none => simp at h; simp [kindOf, ← h]
      | some g => rw [kindOf_some_name hat]; simp at h; simp [← h]

/-- **`patDegree` is sound**: under the carrier's degree law of `G`, with atoms as `DegreeAtom`
says, the degree of a pattern's normal form is the number `patDegree` reads off the pattern,
modulo the group's modulus. -/
theorem patDegree_sound (T : GTheory Sig) {G : SymbolGroup Sig.toGTermSignature}
    (hlaw : G.DegreeLaw T.normTerm) {atom : Sig.GTermPattern → Bool} {tv : Sig.TermValuation}
    (hatom : ∀ p, atom p = true → DegreeAtom T G tv p) (k : Option Sig.FunSym) :
    ∀ (p : Sig.GTermPattern) {d : Int}, patDegree G atom k p = some d →
      G.degree (kindOf k) (T.normTerm (p.eval tv)) % G.modulus = d % G.modulus := by
  have hm : G.modulus = 0 ∨ G.modulus = 2 := by
    unfold SymbolGroup.modulus; split <;> simp
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      intro d h
      match args, ih with
      | [a, b], ih =>
          simp only [patDegree] at h
          split at h
          · subst f
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
              Option.some.injEq] at h
            obtain ⟨da, hda, db, hdb, rfl⟩ := h
            have ha := ih a (by simp) hda
            have hb := ih b (by simp) hdb
            have := hlaw.mul (kindOf k) (a.eval tv) (b.eval tv)
            simp only [SymbolGroup.mulT, GTermPattern.eval_func, List.map_cons,
              List.map_nil] at this ⊢
            rw [this]
            rcases hm with hm | hm <;> rw [hm] at ha hb ⊢ <;>
              (try simp only [Int.emod_zero] at *) <;> omega
          · rw [patDegree_leaf_sound T G hatom h]
      | [a], ih =>
          simp only [patDegree] at h
          split at h
          · rename_i hi
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨da, hda, rfl⟩ := h
            have ha := ih a (by simp) hda
            have := hlaw.inv (kindOf k) (a.eval tv)
            simp only [SymbolGroup.invT, hi, GTermPattern.eval_func, List.map_cons,
              List.map_nil] at this ⊢
            rw [this]
            rcases hm with hm | hm <;> rw [hm] at ha ⊢ <;> (try simp only [Int.emod_zero] at *) <;>
              omega
          · rw [patDegree_leaf_sound T G hatom h]
      | [], _ =>
          simp only [patDegree] at h
          split at h
          · subst f
            simp only [Option.some.injEq] at h
            subst h
            have := hlaw.unit (kindOf k)
            simp only [SymbolGroup.unitT, GTermPattern.eval_func, List.map_nil] at this ⊢
            rw [this]
            simp
          · rw [patDegree_leaf_sound T G hatom h]
      | _ :: _ :: _ :: _, _ =>
          simp only [patDegree] at h
          rw [patDegree_leaf_sound T G hatom h]
  | metaVar m =>
      intro d h
      simp only [patDegree] at h
      rw [patDegree_leaf_sound T G hatom h]
  | fresh n =>
      intro d h
      simp only [patDegree] at h
      rw [patDegree_leaf_sound T G hatom h]
  | const c =>
      intro d h
      simp only [patDegree] at h
      rw [patDegree_leaf_sound T G hatom h]

/-- **What the test takes for an atom of a group is one**, where the metavariables `atoms` denote
atoms and no application is said irreducible (`groupAtom` with no irreducible applications): a
metavariable among `atoms` normalizes to a name, a name to itself, and an argument-wise
application keeps its symbol. -/
theorem groupAtom_degreeAtom_of_atoms (T : GTheory Sig) {atoms : List TermMetaId}
    {tv : Sig.TermValuation} (hat : ∀ m ∈ atoms, IsAtomNorm T (tv m))
    (G : SymbolGroup Sig.toGTermSignature) :
    ∀ p, groupAtom T G atoms [] p = true → DegreeAtom T G tv p := by
  intro p hp
  cases p with
  | metaVar m =>
      simp only [groupAtom, List.contains_iff_mem] at hp
      exact hat m hp
  | fresh n =>
      show (T.normTerm (.fresh n)).IsFresh ∨ _
      rw [T.atomsFixed.1 n]
      exact .inl trivial
  | const c =>
      show _ ∨ (T.normTerm (.const c)).IsConst
      rw [T.atomsFixed.2 c]
      exact .inr trivial
  | func f args =>
      simp only [groupAtom, groupApp, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, Bool.or_eq_true, List.contains_iff_mem] at hp
      obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, hf⟩ := hp
      refine ⟨h₁, fun h => h₂ (by rw [h]), h₃, ?_⟩
      rcases hf with hf | hf
      · exact ⟨_, by rw [GTermPattern.eval_func, T.argwise_sound f hf]⟩
      · cases hf

/-- **A term the test says is never a group's unit is not** (`unitApart`): its normal form has,
modulo the group's modulus, the degree read off it (`patDegree_sound`), which the modulus does not
divide, and the unit's normal form has degree `0` there (`SymbolGroup.DegreeLaw.unit`). -/
theorem unitApart_sound (T : GTheory Sig) {atoms : List TermMetaId} {tv : Sig.TermValuation}
    (hat : ∀ m ∈ atoms, IsAtomNorm T (tv m)) {a p : Sig.GTermPattern}
    (h : unitApart T atoms a p = true) (σ : Sig.TermValuation) :
    T.normTerm (a.eval tv) ≠ T.normTerm (p.eval σ) := by
  unfold unitApart at h
  obtain ⟨G, hG, h⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, hd⟩ := h
  subst hp
  split at hd
  · rename_i d hd'
    have hlaw := (T.groups_sound G hG).2
    have key := patDegree_sound T hlaw (groupAtom_degreeAtom_of_atoms T hat G) none a hd'
    have hu := hlaw.unit (kindOf none)
    intro heq
    rw [heq] at key
    simp only [GTermPattern.eval_func, List.map_nil] at key
    rw [show (GTerm.func G.unit [] : Sig.GTerm) = G.unitT from rfl, hu] at key
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at hd
    exact hd key.symm
  · cases hd

end Tamalean.Core.Refutation.Checker
