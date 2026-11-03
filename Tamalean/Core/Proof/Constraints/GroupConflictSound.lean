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

/-- **`patCoeff` is sound**: under the coefficient law of `G`, where every atom of the pattern is
an atom as `DegreeAtom` says and normalizes to `U` exactly when it is `u`, the coefficient of `U`
in the pattern's normal form is the one `patCoeff` reads, modulo the group's modulus. -/
theorem patCoeff_sound (T : GTheory Sig) {G : SymbolGroup Sig.toGTermSignature}
    (hlaw : G.CoeffLaw T.normTerm) {tv : Sig.TermValuation} {u : Sig.GTermPattern}
    {U : Sig.GTerm} :
    ∀ p : Sig.GTermPattern, (∀ q ∈ G.atomsP p, DegreeAtom T G tv q ∧
      (T.normTerm (q.eval tv) = U ↔ q = u)) →
      G.coeff U (T.normTerm (p.eval tv)) % G.modulus = patCoeff G u p % G.modulus := by
  have hm : G.modulus = 0 ∨ G.modulus = 2 := by
    unfold SymbolGroup.modulus; split <;> simp
  -- a leaf: the coefficient of `U` in its normal form is `1` where it is `u`
  have hleaf : ∀ q : Sig.GTermPattern, DegreeAtom T G tv q ∧
      (T.normTerm (q.eval tv) = U ↔ q = u) →
      G.coeff U (T.normTerm (q.eval tv)) = patCoeff.leaf u q := by
    intro q ⟨hq, hiff⟩
    unfold SymbolGroup.coeff patCoeff.leaf
    rw [degreeAtom_degree hq]
    by_cases h : q = u
    · subst h
      simp [hiff.mpr rfl]
    · have : T.normTerm (q.eval tv) ≠ U := fun h' => h (hiff.mp h')
      simp [h, this]
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      intro hp
      match args, ih, hp with
      | [a, b], ih, hp =>
          by_cases hf : f = G.op
          · subst hf
            simp only [SymbolGroup.atomsP, ↓reduceIte, List.mem_append] at hp
            have ha := ih a (by simp) fun q hq => hp q (.inl hq)
            have hb := ih b (by simp) fun q hq => hp q (.inr hq)
            have := hlaw.mul U (a.eval tv) (b.eval tv)
            simp only [SymbolGroup.mulT, GTermPattern.eval_func, List.map_cons,
              List.map_nil] at this ⊢
            simp only [patCoeff, ↓reduceIte]
            rw [this]
            rcases hm with hm | hm <;> rw [hm] at ha hb ⊢ <;>
              (try simp only [Int.emod_zero] at *) <;> omega
          · have h := hleaf (.func f [a, b]) (hp _ (by simp [SymbolGroup.atomsP, hf]))
            simp only [patCoeff, hf, ↓reduceIte]
            rw [h]
      | [a], ih, hp =>
          by_cases hi : G.inv = some f
          · simp only [SymbolGroup.atomsP, hi, ↓reduceIte] at hp
            have ha := ih a (by simp) hp
            have := hlaw.inv U (a.eval tv)
            simp only [SymbolGroup.invT, hi, GTermPattern.eval_func, List.map_cons,
              List.map_nil] at this ⊢
            simp only [patCoeff, hi, ↓reduceIte]
            rw [this]
            rcases hm with hm | hm <;> rw [hm] at ha ⊢ <;>
              (try simp only [Int.emod_zero] at *) <;> omega
          · have h := hleaf (.func f [a]) (hp _ (by simp [SymbolGroup.atomsP, hi]))
            simp only [patCoeff, hi, ↓reduceIte]
            rw [h]
      | [], _, hp =>
          by_cases hu : f = G.unit
          · subst hu
            have := hlaw.unit U
            simp only [SymbolGroup.unitT, GTermPattern.eval_func, List.map_nil] at this ⊢
            simp only [patCoeff, ↓reduceIte]
            rw [this]
            simp
          · have h := hleaf (.func f []) (hp _ (by simp [SymbolGroup.atomsP, hu]))
            simp only [patCoeff, hu, ↓reduceIte]
            rw [h]
      | a :: b :: c :: rest, _, hp =>
          have h := hleaf (.func f (a :: b :: c :: rest)) (hp _ (by simp [SymbolGroup.atomsP]))
          simp only [patCoeff]
          rw [h]
  | metaVar m =>
      intro hp
      have h := hleaf (.metaVar m) (hp _ (by simp [SymbolGroup.atomsP]))
      simp only [patCoeff]
      rw [h]
  | fresh n =>
      intro hp
      have h := hleaf (.fresh n) (hp _ (by simp [SymbolGroup.atomsP]))
      simp only [patCoeff]
      rw [h]
  | const c =>
      intro hp
      have h := hleaf (.const c) (hp _ (by simp [SymbolGroup.atomsP]))
      simp only [patCoeff]
      rw [h]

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

/-- **The atom conflict is sound** (`atomConflict`): no valuation realizes a context it refutes.
The equation's atoms are atoms (`groupAtom_degreeAtom`) whose normal forms are pairwise unequal
(`atomsApart_sound`), so the coefficient of an atom's normal form in a side's normal form is the
one `patCoeff` reads (`patCoeff_sound`), by the coefficient law, which the carrier's degree law of
the group gives (`DegreeLaw.coeffLaw`).  The two sides have one normal form, so one coefficient
of every atom. -/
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
  simp only [List.any_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨G, hG, lr, hlr, ⟨hall, happ⟩, u, hu, hdiff⟩ := h
  obtain ⟨⟨l, r⟩, h0, rfl⟩ := List.mem_map.mp hlr
  dsimp only at hall happ hu hdiff
  have hlaw := (registry.theory.groups_sound G hG).2.coeffLaw
  have hm : G.modulus = 0 ∨ G.modulus = 2 := by
    unfold SymbolGroup.modulus; split <;> simp
  have heq : registry.theory.normTerm
      ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l).eval
        tv) = registry.theory.normTerm
      ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) r).eval
        tv) := by
    rw [hres, hres]
    exact ctxEqPairs_sound registry henv _ h0
  -- every atom of the equation is an atom, and normalizes to `u`'s normal form exactly when it
  -- is `u`
  have hok : ∀ q ∈ (G.atomsP (resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) l) ++ G.atomsP (resolveN
        (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) r)),
      DegreeAtom registry.theory G tv q ∧
        (registry.theory.normTerm (q.eval tv) = registry.theory.normTerm (u.eval tv) ↔ q = u) := by
    intro q hq
    have hq' := List.mem_eraseDups.mpr hq
    refine ⟨groupAtom_degreeAtom registry henv G q (hall q hq'), ?_, fun h => by rw [h]⟩
    intro hqu
    by_contra hne
    have := happ q hq' u hu
    simp only [Bool.or_eq_true, decide_eq_true_eq, hne, false_or] at this
    refine atomsApart_sound registry henv ?_ (sortConds_resCond registry henv hres) this hqu
    intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp he
    dsimp only
    rw [hres, hres]
    exact negEqs_sound registry henv _ hxy
  have h1 := patCoeff_sound registry.theory hlaw _ fun q hq => hok q (List.mem_append_left _ hq)
  have h2 := patCoeff_sound registry.theory hlaw _ fun q hq => hok q (List.mem_append_right _ hq)
  rw [heq] at h1
  simp only [bne_iff_ne, ne_eq] at hdiff
  rcases hm with hm | hm <;> rw [hm] at h1 h2 hdiff <;>
    (try simp only [Int.emod_zero] at h1 h2 hdiff) <;> omega

end Tamalean.Core.Refutation.Checker
