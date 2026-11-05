module

public import Tamalean.Engine.Proof.Constraints.GroupConflict
public import Tamalean.Core.Proof.Constraints.IrreducibleSound
import Tamalean.Core.Proof.Constraints.SortedClashSound
import Tamalean.Core.Proof.Constraints.OpenEqualitySound
import Tamalean.Core.Proof.Constraints.AtomDistinctSound
import Tamalean.Core.Theory.GroupsSound

/-!
# A group term against atoms, by degrees: the proofs

The group conflict (`groupConflict`) is sound by the carrier's degree law of the group
(`SymbolGroup.DegreeLaw`, which `GTheory.groups` records): the degree of a group term's normal form
is, modulo the group's modulus, the number `patDegree` reads off the term, where every leaf it
takes for an atom has a normal form that is a name, or an application of a symbol outside the
group (`patDegree_sound`).  A sorted metavariable's value normalizes to a name, a name to itself,
an application at an argument-wise symbol to an application of that symbol, and so does an
irreducible application (`irreducibleApps_res`).  So two sides of an equation whose degrees differ
have different normal forms, and a term sorted as a name has a name's degree.  The code is in
`GroupConflict.lean`.
-/

public section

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

/-- **What the tests take for an atom of a group is one** (`groupAtom`): a sorted metavariable's
value normalizes to a name, a name to itself, an argument-wise application keeps its symbol, and
so does an irreducible application after the context's definitions (`irreducibleApps_res`). -/
theorem groupAtom_degreeAtom (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {π : Nat → Nat → Option (Nat × Nat)} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (G : SymbolGroup Sig.toGTermSignature) :
    ∀ p, groupAtom registry.theory G (closeUnderDefs (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) (atomMetas ctx))
      ((irreducibleApps ctx).map (resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1))) p = true →
      DegreeAtom registry.theory G tv p := by
  have hdefs := ctxDefs_sound registry henv
  have hat := closeUnderDefs_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx).length + 1) (IsAtomNorm registry.theory)
    (fun a b h ha => by simpa [IsAtomNorm, h] using ha) (atomMetas_sound registry henv)
  intro p hp
  cases p with
  | metaVar m =>
      simp only [groupAtom, List.contains_iff_mem] at hp
      exact hat m hp
  | fresh n =>
      show (registry.theory.normTerm (.fresh n)).IsFresh ∨ _
      rw [registry.theory.atomsFixed.1 n]
      exact .inl trivial
  | const c =>
      show _ ∨ (registry.theory.normTerm (.const c)).IsConst
      rw [registry.theory.atomsFixed.2 c]
      exact .inr trivial
  | func f args =>
      simp only [groupAtom, groupApp, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, Bool.or_eq_true, List.contains_iff_mem] at hp
      obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, hf⟩ := hp
      refine ⟨h₁, fun h => h₂ (by rw [h]), h₃, ?_⟩
      rcases hf with hf | hf
      · exact ⟨_, by rw [GTermPattern.eval_func, registry.theory.argwise_sound f hf]⟩
      · obtain ⟨g, bs, hg, hnorm⟩ := irreducibleApps_res registry henv hf
        obtain ⟨rfl, rfl⟩ := GTermPattern.func.inj hg
        exact ⟨_, hnorm⟩

/-- **The group conflict is sound** (`groupConflict`): no valuation realizes a context it refutes.
The atoms it reads degrees off are atoms as `DegreeAtom` says (a sorted metavariable's value
normalizes to a name, a name to itself, an argument-wise application keeps its symbol, and so
does an irreducible application, `irreducibleApps_res`), so a side's degree is, modulo the
group's modulus, the number `patDegree` reads (`patDegree_sound`), by the carrier's degree law of
the group.  The two sides of an equation have one normal form, so one degree; a term a sort
condition is on normalizes to a name, of degree `1`, and `0` at every head. -/
theorem groupConflict_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (h : groupConflict registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  unfold groupConflict at h
  dsimp only at h
  split at h
  · cases h
  have hdefs := ctxDefs_sound registry henv
  have hres := resolveN_sound registry.theory tv hdefs ((ctxDefs registry.theory ctx).length + 1)
  simp only [List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨G, hG, h⟩ := h
  have hlaw := (registry.theory.groups_sound G hG).2
  have hm : G.modulus = 0 ∨ G.modulus = 2 := by
    unfold SymbolGroup.modulus; split <;> simp
  -- the atoms the test reads degrees off are atoms
  have hatom := groupAtom_degreeAtom registry henv G
  have key := patDegree_sound registry.theory hlaw hatom
  rcases h with ⟨lr, hlr, k, -, hk⟩ | ⟨p, hp, k, -, hk⟩
  · -- an equation whose sides differ in degree
    obtain ⟨⟨l, r⟩, h0, rfl⟩ := List.mem_map.mp hlr
    have heq : registry.theory.normTerm
        ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l).eval
          tv) = registry.theory.normTerm
        ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) r).eval
          tv) := by
      rw [hres, hres]
      exact ctxEqPairs_sound registry henv _ h0
    split at hk
    · rename_i a b ha hb
      have h1 := key k _ ha
      have h2 := key k _ hb
      rw [heq] at h1
      simp only [bne_iff_ne, ne_eq] at hk
      rcases hm with hm | hm <;> rw [hm] at h1 h2 hk <;>
        (try simp only [Int.emod_zero] at h1 h2 hk) <;> omega
    · cases hk
  · -- a term sorted as a name whose degree is not a name's
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    split at hk
    · rename_i a ha
      have h1 := key k _ ha
      have hatm := sortConds_atom registry henv c hc
      simp only [Function.comp_apply, hres] at h1
      have hdeg : G.degree (kindOf k) (registry.theory.normTerm ((condPattern c).eval tv)) =
          if k.isNone then 1 else 0 := by
        rw [degree_name G _ hatm]
        cases k with
        | none => rfl
        | some g => simp [kindOf_some_name hatm]
      rw [hdeg] at h1
      simp only [bne_iff_ne, ne_eq] at hk
      rcases hm with hm | hm <;> rw [hm] at h1 hk <;>
        (try simp only [Int.emod_zero] at h1 hk) <;> cases k <;> simp at h1 hk <;> omega
    · cases hk

/-! ## Atoms that are pairwise apart -/

/-- **An atom's degree**: where `DegreeAtom` holds, the degree of the normal form counts it alone,
as `1` if it is of the kind. -/
theorem degreeAtom_degree {T : GTheory Sig} {G : SymbolGroup Sig.toGTermSignature}
    {tv : Sig.TermValuation} {p : Sig.GTermPattern} (hp : DegreeAtom T G tv p)
    (q : Sig.GTerm → Bool) :
    G.degree q (T.normTerm (p.eval tv)) = bif q (T.normTerm (p.eval tv)) then 1 else 0 := by
  cases p with
  | func f args =>
      obtain ⟨h₁, h₂, h₃, bs, hbs⟩ := hp
      rw [hbs]
      exact degree_func_other G q h₁ h₂ h₃ bs
  | metaVar _ | fresh _ | const _ => exact degree_name G q hp

/-- **The coefficient law over a pattern**: the coefficient of `U` in a pattern's normal form is
the sum of its coefficients in the normal forms of the pattern's atoms, with their signs
(`patSum`), modulo the group's modulus. -/
theorem patSum_coeff (T : GTheory Sig) {G : SymbolGroup Sig.toGTermSignature}
    (hlaw : G.CoeffLaw T.normTerm) (tv : Sig.TermValuation) (U : Sig.GTerm) :
    ∀ p : Sig.GTermPattern, G.coeff U (T.normTerm (p.eval tv)) % G.modulus =
      patSum G (fun q => G.coeff U (T.normTerm (q.eval tv))) p % G.modulus := by
  have hm : G.modulus = 0 ∨ G.modulus = 2 := by
    unfold SymbolGroup.modulus; split <;> simp
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      match args, ih with
      | [a, b], ih =>
          by_cases hf : f = G.op
          · subst hf
            have ha := ih a (by simp)
            have hb := ih b (by simp)
            have := hlaw.mul U (a.eval tv) (b.eval tv)
            simp only [SymbolGroup.mulT, GTermPattern.eval_func, List.map_cons,
              List.map_nil] at this ⊢
            simp only [patSum, ↓reduceIte]
            rw [this]
            rcases hm with hm | hm <;> rw [hm] at ha hb ⊢ <;>
              (try simp only [Int.emod_zero] at *) <;> omega
          · simp only [patSum, hf, ↓reduceIte]
      | [a], ih =>
          by_cases hi : G.inv = some f
          · have ha := ih a (by simp)
            have := hlaw.inv U (a.eval tv)
            simp only [SymbolGroup.invT, hi, GTermPattern.eval_func, List.map_cons,
              List.map_nil] at this ⊢
            simp only [patSum, hi, ↓reduceIte]
            rw [this]
            rcases hm with hm | hm <;> rw [hm] at ha ⊢ <;>
              (try simp only [Int.emod_zero] at *) <;> omega
          · simp only [patSum, hi, ↓reduceIte]
      | [], _ =>
          by_cases hu : f = G.unit
          · subst hu
            have := hlaw.unit U
            simp only [SymbolGroup.unitT, GTermPattern.eval_func, List.map_nil] at this ⊢
            simp only [patSum, ↓reduceIte]
            rw [this]
            simp
          · simp only [patSum, hu, ↓reduceIte]
      | _ :: _ :: _ :: _, _ => simp only [patSum]
  | metaVar _ | fresh _ | const _ => simp only [patSum]

/-- **One atom out of a sum**: the sum over a pattern's atoms is the sum with `w` zero at `q`, and
the coefficient of `q` times `w q`. -/
theorem patSum_split (G : SymbolGroup Sig.toGTermSignature) (w : Sig.GTermPattern → Int)
    (q : Sig.GTermPattern) : ∀ p : Sig.GTermPattern,
    patSum G w p = patSum G (fun x => if x = q then 0 else w x) p + patCoeff G q p * w q := by
  have leaf : ∀ x : Sig.GTermPattern,
      w x = (if x = q then 0 else w x) + (if x = q then 1 else 0) * w q := by
    intro x; by_cases h : x = q <;> simp [h]
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      match args, ih with
      | [a, b], ih =>
          by_cases hf : f = G.op
          · subst hf
            have ha := ih a (by simp)
            have hb := ih b (by simp)
            simp only [patCoeff] at ha hb ⊢
            simp only [patSum, ↓reduceIte]
            rw [ha, hb, Int.add_mul]
            omega
          · simp only [patCoeff, patSum, hf, ↓reduceIte]
            exact leaf _
      | [a], ih =>
          by_cases hi : G.inv = some f
          · have ha := ih a (by simp)
            simp only [patCoeff] at ha ⊢
            simp only [patSum, hi, ↓reduceIte]
            rw [ha, Int.neg_mul]
            omega
          · simp only [patCoeff, patSum, hi, ↓reduceIte]
            exact leaf _
      | [], _ =>
          by_cases hu : f = G.unit
          · subst hu
            simp [patCoeff, patSum]
          · simp only [patCoeff, patSum, hu, ↓reduceIte]
            exact leaf _
      | _ :: _ :: _ :: _, _ =>
          simp only [patCoeff, patSum]
          exact leaf _
  | metaVar _ | fresh _ | const _ =>
      simp only [patCoeff, patSum]
      exact leaf _

/-- A sum over a pattern's atoms reads `w` at its atoms only. -/
theorem patSum_congr (G : SymbolGroup Sig.toGTermSignature) {w w' : Sig.GTermPattern → Int} :
    ∀ p : Sig.GTermPattern, (∀ x ∈ G.atomsP p, w x = w' x) → patSum G w p = patSum G w' p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      intro hp
      match args, ih, hp with
      | [a, b], ih, hp =>
          by_cases hf : f = G.op
          · subst hf
            simp only [SymbolGroup.atomsP, ↓reduceIte, List.mem_append] at hp
            simp only [patSum, ↓reduceIte]
            rw [ih a (by simp) fun x hx => hp x (.inl hx), ih b (by simp) fun x hx => hp x (.inr hx)]
          · simp only [patSum, hf, ↓reduceIte]
            exact hp _ (by simp [SymbolGroup.atomsP, hf])
      | [a], ih, hp =>
          by_cases hi : G.inv = some f
          · simp only [SymbolGroup.atomsP, hi, ↓reduceIte] at hp
            simp only [patSum, hi, ↓reduceIte]
            rw [ih a (by simp) hp]
          · simp only [patSum, hi, ↓reduceIte]
            exact hp _ (by simp [SymbolGroup.atomsP, hi])
      | [], _, hp =>
          by_cases hu : f = G.unit
          · subst hu
            simp only [patSum, ↓reduceIte]
          · simp only [patSum, hu, ↓reduceIte]
            exact hp _ (by simp [SymbolGroup.atomsP, hu])
      | _ :: _ :: _ :: _, _, hp =>
          simp only [patSum]
          exact hp _ (by simp [SymbolGroup.atomsP])
  | metaVar _ | fresh _ | const _ =>
      intro hp
      simp only [patSum]
      exact hp _ (by simp [SymbolGroup.atomsP])

/-- A sum of zeros. -/
theorem patSum_zero (G : SymbolGroup Sig.toGTermSignature) :
    ∀ p : Sig.GTermPattern, patSum G (fun _ => 0) p = 0 := by
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      match args, ih with
      | [a, b], ih =>
          by_cases hf : f = G.op
          · subst hf
            simp only [patSum, ↓reduceIte, ih a (by simp), ih b (by simp), Int.add_zero]
          · simp only [patSum, hf, ↓reduceIte]
      | [a], ih =>
          by_cases hi : G.inv = some f
          · simp only [patSum, hi, ↓reduceIte, ih a (by simp), Int.neg_zero]
          · simp only [patSum, hi, ↓reduceIte]
      | [], _ => by_cases hu : f = G.unit <;> simp [patSum, hu]
      | _ :: _ :: _ :: _, _ => simp only [patSum]
  | metaVar _ | fresh _ | const _ => simp only [patSum]

/-- `gcdList` divides every integer of its list. -/
theorem gcdList_dvd : ∀ {xs : List Int} {a : Int}, a ∈ xs → (gcdList xs : Int) ∣ a
  | b :: bs, a, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Int.gcd_dvd_left _ _
      · exact Int.dvd_trans (Int.gcd_dvd_right _ _) (gcdList_dvd h)

/-- **Atoms out of an equation's sides, one by one**: where `g` divides each atom's difference of
coefficients on the two sides times `w` at it, `g` divides the difference of the two sums less
the difference with `w` zero at all of them. -/
theorem patSum_zeroOn (G : SymbolGroup Sig.toGTermSignature) (l r : Sig.GTermPattern) (g : Int) :
    ∀ (F : List Sig.GTermPattern) (w : Sig.GTermPattern → Int),
      (∀ q ∈ F, g ∣ (patCoeff G q l - patCoeff G q r) * w q) →
      g ∣ (patSum G w l - patSum G w r) - (patSum G (fun x => if x ∈ F then 0 else w x) l -
        patSum G (fun x => if x ∈ F then 0 else w x) r)
  | [], w, _ => by simp
  | q :: F, w, hF => by
      have hw : (fun x => if x ∈ q :: F then 0 else w x) =
          (fun x => if x ∈ F then 0 else (fun y => if y = q then 0 else w y) x) := by
        funext x
        by_cases h₁ : x = q <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
      have ih := patSum_zeroOn G l r g F (fun y => if y = q then 0 else w y) (by
        intro x hx
        by_cases h : x = q
        · simp [h]
        · simpa [h] using hF x (List.mem_cons_of_mem _ hx))
      have hq := hF q List.mem_cons_self
      rw [hw, patSum_split G w q l, patSum_split G w q r]
      have e : ∀ A B C D cl cr x : Int,
          A + cl * x - (B + cr * x) - (C - D) = (cl - cr) * x + ((A - B) - (C - D)) := by
        intros; rw [Int.sub_mul]; omega
      rw [e]
      exact Int.dvd_add hq ih

/-- An atom's coefficient in its normal form: `1` at the normal form, `0` at any other term. -/
theorem degreeAtom_coeff {T : GTheory Sig} {G : SymbolGroup Sig.toGTermSignature}
    {tv : Sig.TermValuation} {p : Sig.GTermPattern} (hp : DegreeAtom T G tv p) (U : Sig.GTerm) :
    G.coeff U (T.normTerm (p.eval tv)) = if T.normTerm (p.eval tv) = U then 1 else 0 := by
  unfold SymbolGroup.coeff
  rw [degreeAtom_degree hp]
  by_cases h : T.normTerm (p.eval tv) = U <;> simp [h]

/-- **The count of one atom refutes an equation** (the core of `atomConflict_sound`): the sides
`L` and `R` have one normal form, `u` is an atom, and every atom of the sides but `u` and those
of `free` is an atom whose normal form is not `u`'s.  The coefficient of `u`'s normal form `U` is
`1` in `u`, `0` in those, and some integer in the atoms of `free`; so the difference of the counts
of `u` on the two sides is, modulo the group's modulus, a sum of the differences of the counts of
the atoms of `free`, each times an integer, and the greatest common divisor of those and the
modulus divides it. -/
theorem atomConflict_core (T : GTheory Sig) {G : SymbolGroup Sig.toGTermSignature}
    (hlaw : G.CoeffLaw T.normTerm) (tv : Sig.TermValuation) {L R : Sig.GTermPattern}
    (heq : T.normTerm (L.eval tv) = T.normTerm (R.eval tv)) {us : List Sig.GTermPattern}
    (hus : ∀ x, x ∈ G.atomsP L ∨ x ∈ G.atomsP R → x ∈ us) {u : Sig.GTermPattern}
    (hu : DegreeAtom T G tv u) {free : List Sig.GTermPattern}
    (hknown : ∀ q ∈ us, q ≠ u → q ∉ free →
      DegreeAtom T G tv q ∧ T.normTerm (q.eval tv) ≠ T.normTerm (u.eval tv))
    (hdiv : (patCoeff G u L - patCoeff G u R) %
      (Int.gcd G.modulus (gcdList (free.map fun v => patCoeff G v L - patCoeff G v R)) : Int)
        ≠ 0) : False := by
  have hm : G.modulus = 0 ∨ G.modulus = 2 := by
    unfold SymbolGroup.modulus; split <;> simp
  generalize hg : (Int.gcd G.modulus (gcdList (free.map fun v =>
    patCoeff G v L - patCoeff G v R)) : Int) = g at hdiv
  have hgm : g ∣ G.modulus := hg ▸ Int.gcd_dvd_left _ _
  have hgd : ∀ q ∈ free, g ∣ patCoeff G q L - patCoeff G q R := fun q hq =>
    hg ▸ Int.dvd_trans (Int.gcd_dvd_right _ _) (gcdList_dvd (List.mem_map_of_mem hq))
  -- the coefficients of `U` in the normal forms of the atoms
  let f : Sig.GTermPattern → Int := fun q => G.coeff (T.normTerm (u.eval tv)) (T.normTerm (q.eval tv))
  have hfu : f u = 1 := by simp [f, degreeAtom_coeff hu]
  -- the two sides, by the coefficient law: their sums differ by a multiple of the modulus
  have h1 : G.coeff (T.normTerm (u.eval tv)) (T.normTerm (L.eval tv)) % G.modulus =
      patSum G f L % G.modulus := patSum_coeff T hlaw tv _ L
  have h2 : G.coeff (T.normTerm (u.eval tv)) (T.normTerm (R.eval tv)) % G.modulus =
      patSum G f R % G.modulus := patSum_coeff T hlaw tv _ R
  rw [heq, h2] at h1
  have hD : g ∣ patSum G f L - patSum G f R := by
    refine Int.dvd_trans hgm ?_
    rcases hm with hm | hm <;> rw [hm] at h1
    · simp only [Int.emod_zero] at h1
      rw [hm, h1, Int.sub_self]
      exact Int.dvd_zero _
    · rw [hm]
      exact Int.dvd_of_emod_eq_zero (by omega)
  -- every atom but `u` out, one by one
  have hz := patSum_zeroOn G L R g (us.filter fun q => !decide (q = u)) f (by
    intro q hq
    obtain ⟨hqus, hqu⟩ := List.mem_filter.mp hq
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hqu
    by_cases hqf : q ∈ free
    · exact Int.dvd_trans (hgd q hqf) (Int.dvd_mul_right _ _)
    · obtain ⟨hqa, hqne⟩ := hknown q hqus hqu hqf
      have : f q = 0 := by simp [f, degreeAtom_coeff hqa, hqne]
      rw [this, Int.mul_zero]
      exact Int.dvd_zero _)
  -- what is left is the count of `u`
  have hleft : ∀ P : Sig.GTermPattern, (∀ x ∈ G.atomsP P, x ∈ us) →
      patSum G (fun x => if x ∈ us.filter (fun q => !decide (q = u)) then 0 else f x) P =
        patCoeff G u P := by
    intro P hP
    refine patSum_congr G P fun x hx => ?_
    by_cases hxu : x = u
    · subst hxu
      simp [hfu]
    · have : x ∈ us.filter (fun q => !decide (q = u)) :=
        List.mem_filter.mpr ⟨hP x hx, by simp [hxu]⟩
      simp [this, hxu]
  rw [hleft L fun x hx => hus x (.inl hx), hleft R fun x hx => hus x (.inr hx)] at hz
  have : g ∣ patCoeff G u L - patCoeff G u R := by
    have e := Int.dvd_sub hD hz
    rwa [show ∀ a b : Int, a - (a - b) = b from fun a b => by omega] at e
  exact hdiv (Int.emod_eq_zero_of_dvd this)

/-- **The sort `knownSort` reads is the normal form's**, where every condition of `sorts` holds. -/
theorem knownSort_sound {T : GTheory Sig} {tv : Sig.TermValuation}
    {sorts : List (GTermCondition Sig.toGTermSignature)} (hsorts : ∀ c ∈ sorts, c.evalT T tv)
    {p : Sig.GTermPattern} {x : Bool} (h : knownSort sorts p = some x) :
    if x then (T.normTerm (p.eval tv)).IsFresh else (T.normTerm (p.eval tv)).IsConst := by
  have hcond : ∀ (y : Bool), (if sorts.contains (.isFresh p) then some true
      else if sorts.contains (.isConst p) then some false else none) = some y →
      if y then (T.normTerm (p.eval tv)).IsFresh else (T.normTerm (p.eval tv)).IsConst := by
    intro y hy
    split at hy
    · rename_i hc
      cases hy
      exact hsorts _ (List.contains_iff_mem.mp hc)
    · split at hy
      · rename_i hc
        cases hy
        exact hsorts _ (List.contains_iff_mem.mp hc)
      · cases hy
  cases p with
  | fresh n =>
      cases h
      show (T.normTerm (.fresh n)).IsFresh
      rw [T.atomsFixed.1 n]
      trivial
  | const c =>
      cases h
      show (T.normTerm (.const c)).IsConst
      rw [T.atomsFixed.2 c]
      trivial
  | metaVar m => exact hcond x h
  | func f args => exact hcond x h

/-- **Two atoms the test tells apart have different normal forms**: by a negated equation (of
`neqs`, which hold), the theory's clash test, the heads of their normal forms
(`knownHead_sound`), or their sorts (`knownSort_sound`, where the conditions of `sorts` hold). -/
theorem atomsApart_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {π : Nat → Nat → Option (Nat × Nat)} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {neqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (hneqs : ∀ e ∈ neqs,
      registry.theory.normTerm (e.1.eval tv) ≠ registry.theory.normTerm (e.2.eval tv))
    {sorts : List (GTermCondition Sig.toGTermSignature)}
    (hsorts : ∀ c ∈ sorts, c.evalT registry.theory tv) {a b : Sig.GTermPattern}
    (h : atomsApart registry.theory neqs
      (irreducibleHeads (resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1)) ctx)
      ((sortConds ctx).map fun c => resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) (condPattern c)) sorts a b = true) :
    registry.theory.normTerm (a.eval tv) ≠ registry.theory.normTerm (b.eval tv) := by
  have hres := resolveN_sound registry.theory tv (ctxDefs_sound registry henv)
    ((ctxDefs registry.theory ctx).length + 1)
  unfold atomsApart at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨e, he, hab⟩ := List.any_eq_true.mp h
    have hne := hneqs e he
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact fun h' => hne h'.symm
  · exact registry.theory.clashTerm_sound h tv tv
  · split at h
    · rename_i ha hb hka hkb
      have sa := knownHead_sound registry henv hres hka
      have sb := knownHead_sound registry henv hres hkb
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      intro heq
      cases ha with
      | none =>
          cases hb with
          | none => exact h rfl
          | some g =>
              obtain ⟨bs, hbs⟩ := sb
              exact sa g bs (heq.trans hbs)
      | some g =>
          obtain ⟨bs, hbs⟩ := sa
          cases hb with
          | none => exact sb g bs (heq.symm.trans hbs)
          | some g' =>
              obtain ⟨bs', hbs'⟩ := sb
              rw [hbs, hbs'] at heq
              cases heq
              exact h rfl
    · cases h
  · split at h
    · rename_i x y hka hkb
      have sa := knownSort_sound hsorts hka
      have sb := knownSort_sound hsorts hkb
      intro heq
      rw [heq] at sa
      generalize registry.theory.normTerm (b.eval tv) = t at sa sb
      cases x <;> cases y <;> simp at h <;> cases t <;>
        simp_all [GTerm.IsFresh, GTerm.IsConst]
    · cases h

/-- The context's sort conditions, read through its definitions, hold. -/
theorem sortConds_resCond (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {π : Nat → Nat → Option (Nat × Nat)} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {res : Sig.GTermPattern → Sig.GTermPattern}
    (hres : ∀ p, registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv))
    : ∀ c ∈ (sortConds ctx).map (resCond res), c.evalT registry.theory tv := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  obtain ⟨d, hd, hdc⟩ := List.mem_filterMap.mp hc0
  cases d with
  | termCondition cond =>
      simp only [Option.some.injEq] at hdc
      subst hdc
      have hcond := henv _ hd
      cases cond <;>
        simpa only [Constraint.holds, GTermCondition.evalT, resCond, hres] using hcond
  | _ => simp at hdc

/-- **A term whose normal form is a name, by the counts of its atoms** (the core of the second
half of `atomConflict_sound`): the name's coefficient in itself is `1`, and, by the coefficient
law, the sum of the counts of the term's atoms, each times the name's coefficient in that atom's
normal form, modulo the group's modulus; so the greatest common divisor of the counts and the
modulus divides `1`. -/
theorem sortedCount_core (T : GTheory Sig) {G : SymbolGroup Sig.toGTermSignature}
    (hlaw : G.CoeffLaw T.normTerm) (tv : Sig.TermValuation) {p : Sig.GTermPattern}
    (hp : (T.normTerm (p.eval tv)).IsFresh ∨ (T.normTerm (p.eval tv)).IsConst)
    (hdiv : (1 : Int) % (Int.gcd G.modulus
      (gcdList ((G.atomsP p).eraseDups.map fun v => patCoeff G v p)) : Int) ≠ 0) : False := by
  have hm : G.modulus = 0 ∨ G.modulus = 2 := by
    unfold SymbolGroup.modulus; split <;> simp
  generalize hg : (Int.gcd G.modulus
    (gcdList ((G.atomsP p).eraseDups.map fun v => patCoeff G v p)) : Int) = g at hdiv
  have hgm : g ∣ G.modulus := hg ▸ Int.gcd_dvd_left _ _
  have hgd : ∀ q ∈ (G.atomsP p).eraseDups, g ∣ patCoeff G q p := fun q hq =>
    hg ▸ Int.dvd_trans (Int.gcd_dvd_right _ _) (gcdList_dvd (List.mem_map_of_mem hq))
  let f : Sig.GTermPattern → Int :=
    fun q => G.coeff (T.normTerm (p.eval tv)) (T.normTerm (q.eval tv))
  have h1 : G.coeff (T.normTerm (p.eval tv)) (T.normTerm (p.eval tv)) % G.modulus =
      patSum G f p % G.modulus := patSum_coeff T hlaw tv _ p
  have hself : G.coeff (T.normTerm (p.eval tv)) (T.normTerm (p.eval tv)) = 1 := by
    unfold SymbolGroup.coeff
    rw [degree_name G _ hp]
    simp
  rw [hself] at h1
  have hD : g ∣ 1 - patSum G f p := by
    refine Int.dvd_trans hgm ?_
    rcases hm with hm | hm <;> rw [hm] at h1
    · simp only [Int.emod_zero] at h1
      rw [hm, ← h1, Int.sub_self]
      exact Int.dvd_zero _
    · rw [hm]
      exact Int.dvd_of_emod_eq_zero (by omega)
  -- every atom out, one by one, against the unit, which has none
  have hunit : ∀ w : Sig.GTermPattern → Int, patSum G w (.func G.unit []) = 0 := by
    intro w; simp [patSum]
  have hz := patSum_zeroOn G p (.func G.unit []) g (G.atomsP p).eraseDups f (by
    intro q hq
    have : patCoeff G q (.func G.unit []) = 0 := hunit _
    rw [this, Int.sub_zero]
    exact Int.dvd_trans (hgd q hq) (Int.dvd_mul_right _ _))
  have hz0 : patSum G (fun x => if x ∈ (G.atomsP p).eraseDups then 0 else f x) p = 0 := by
    rw [patSum_congr G p (w' := fun _ => 0) (fun x hx => ite_eq_left (List.mem_eraseDups.mpr hx)),
      patSum_zero]
  rw [hunit, hunit, hz0] at hz
  simp only [Int.sub_zero] at hz
  have : g ∣ 1 := by
    have e := Int.dvd_add hD hz
    rwa [Int.sub_add_cancel] at e
  exact hdiv (Int.emod_eq_zero_of_dvd this)

/-- **The atom conflict is sound** (`atomConflict`): no valuation realizes a context it refutes.
The equation's sides, after the context's definitions, have one normal form; its atom `u` is an
atom (`groupAtom_degreeAtom`), and so is every other atom of the sides but those the test leaves
free, whose normal forms are not `u`'s (`atomsApart_sound`); so `atomConflict_core` applies, by
the coefficient law, which the carrier's degree law of the group gives (`DegreeLaw.coeffLaw`). -/
theorem atomConflict_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (h : atomConflict registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  unfold atomConflict at h
  dsimp only at h
  split at h
  · cases h
  have hres := resolveN_sound registry.theory tv (ctxDefs_sound registry henv)
    ((ctxDefs registry.theory ctx).length + 1)
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
  obtain ⟨G, hG, h | ⟨p, hp, hdiv⟩⟩ := h
  rotate_left
  · -- a term a sort condition says is a name
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    have hat := sortConds_atom registry henv c hc
    rw [IsAtomNorm, ← hres] at hat
    exact sortedCount_core registry.theory (registry.theory.groups_sound G hG).2.coeffLaw tv hat
      (by simpa only [bne_iff_ne, ne_eq] using hdiv)
  obtain ⟨lr, hlr, u, hu, hatom, hdiv⟩ := h
  obtain ⟨⟨l, r⟩, h0, rfl⟩ := List.mem_map.mp hlr
  dsimp only at hu hatom hdiv
  have heq : registry.theory.normTerm
      ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l).eval
        tv) = registry.theory.normTerm
      ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) r).eval
        tv) := by
    rw [hres, hres]
    exact ctxEqPairs_sound registry henv _ h0
  have hneqs : ∀ e ∈ (negEqs ctx).map fun (a, b) =>
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a,
        resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) b),
      registry.theory.normTerm (e.1.eval tv) ≠ registry.theory.normTerm (e.2.eval tv) := by
    intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp he
    dsimp only
    rw [hres, hres]
    exact negEqs_sound registry henv _ hxy
  refine atomConflict_core registry.theory (registry.theory.groups_sound G hG).2.coeffLaw tv heq
    (fun x hx => List.mem_eraseDups.mpr (List.mem_append.mpr hx))
    (groupAtom_degreeAtom registry henv G u hatom) (fun q hq hqu hqf => ?_)
    (by simpa only [bne_iff_ne, ne_eq] using hdiv)
  rw [List.mem_filter, not_and] at hqf
  have hp := hqf hq
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, decide_eq_true_eq, hqu,
    false_or, Bool.and_eq_true] at hp
  exact ⟨groupAtom_degreeAtom registry henv G q hp.1,
    atomsApart_sound registry henv hneqs (sortConds_resCond registry henv hres) hp.2⟩

end Tamalean.Core.Refutation.Checker
