module

public import Tamalean.Engine.Proof.Constraints.SumAtoms
public import Tamalean.Metatheory.Proof.Constraints.SortedClashSound
public import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
public import Tamalean.Metatheory.Theory.SumsSound

/-!
# A name a sum keeps: the proof

What `keptNames` finds in a side are names the chain reads in its normal form
(`keptNames_sound`), by the carrier's law of its sums; what `noNames` accepts reads no name
(`noNames_sound`).  So a context whose equation has one on one side and the other on the other has
no realization (`sumAtomClash_sound`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.SumLevel (kept isName Law Law.cons mem_kept kept_name mem_kept_atom)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (T : GTheory Sig)
  {tv : Sig.TermValuation}

/-- A name the chain reads in its own normal form. -/
theorem keptName_atom {c : List (SumLevel Sig.toGTermSignature)} (hc : c ≠ []) {t : Sig.GTerm}
    (ht : (T.normTerm t).IsFresh ∨ (T.normTerm t).IsConst) :
    isName (T.normTerm t) = true ∧ T.normTerm t ∈ kept c (T.normTerm t) := by
  obtain ⟨L, Ls, rfl⟩ := List.exists_cons_of_ne_nil hc
  have hn : isName (T.normTerm t) = true := by
    rcases ht with ht | ht <;> revert ht <;> cases T.normTerm t <;> simp [GTerm.IsFresh,
      GTerm.IsConst, isName]
  exact ⟨hn, kept_name hn⟩

/-- The normal form of an application the carrier keeps at its arity. -/
theorem normTerm_splitsArgs {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : T.splitsArgs f args.length = true) :
    T.normTerm ((GTermPattern.func f args).eval tv) =
      .func f (args.map fun p => T.normTerm (p.eval tv)) := by
  rw [GTermPattern.eval_func, T.splitsArgs_sound (by simpa using h), List.map_map]
  rfl

mutual

/-- **What `keptNames` finds is a name the chain reads** in the side's normal form, where the
metavariables among `atoms` are names. -/
theorem keptNames_sound {atoms : List TermMetaId}
    (hat : ∀ m ∈ atoms, IsAtomNorm T (tv m)) :
    ∀ (c : List (SumLevel Sig.toGTermSignature)) (p : Sig.GTermPattern), Law T.normTerm c →
      ∀ w ∈ keptNames T atoms c p, isName (T.normTerm (w.eval tv)) = true ∧
        T.normTerm (w.eval tv) ∈ kept c (T.normTerm (p.eval tv))
  | [], _, _, w, hw => by simp [keptNames] at hw
  | L :: Ls, .fresh n, _, w, hw => by
      simp only [keptNames, List.mem_singleton] at hw
      subst hw
      exact keptName_atom T (by simp) (.inl (by simp [T.atomsFixed.1, GTerm.IsFresh]))
  | L :: Ls, .const s, _, w, hw => by
      simp only [keptNames, List.mem_singleton] at hw
      subst hw
      exact keptName_atom T (by simp) (.inr (by simp [T.atomsFixed.2, GTerm.IsConst]))
  | L :: Ls, .metaVar m, _, w, hw => by
      simp only [keptNames] at hw
      split at hw
      · rw [List.mem_singleton] at hw
        subst hw
        exact keptName_atom T (by simp) (hat m (by simpa using ‹atoms.contains m = true›))
      · simp at hw
  | L :: Ls, .func f args, hlaw, w, hw => by
      simp only [keptNames] at hw
      split at hw
      · -- a sum at the first level
        rename_i hs
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
        obtain ⟨rfl, hl⟩ := hs
        match args, hl, hw with
        | [a, b], _, hw =>
          obtain ⟨p, hp, hn, hk⟩ := keptNamesAll_sound hat (L :: Ls) [a, b] hlaw w hw
          simp only [GTermPattern.eval_func, List.map_cons, List.map_nil]
          rcases List.mem_pair.mp hp with rfl | rfl
          · exact ⟨hn, ((Law.cons.mp hlaw).1 (p.eval tv) (b.eval tv) _ hn hk).1⟩
          · exact ⟨hn, ((Law.cons.mp hlaw).1 (p.eval tv) (a.eval tv) _ hn hk).2⟩
      · -- an application of the level's kept symbol
        rename_i hs
        split at hw
        · rename_i g i hin
          split at hw
          · rename_i hg
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
              decide_eq_false_iff_not] at hg
            obtain ⟨⟨rfl, hu⟩, hk⟩ := hg
            obtain ⟨p, hp, hn, hkp⟩ := keptNamesAt_sound hat Ls i args (Law.cons.mp hlaw).2 w hw
            refine ⟨hn, ?_⟩
            rw [normTerm_splitsArgs T hk, mem_kept_atom (by simpa using hs) hu hn]
            exact ⟨i, hin, _, by simp [hp], hkp⟩
          · simp at hw
        · simp at hw

/-- `keptNames_sound` for a list: a part found is found in one of the patterns. -/
theorem keptNamesAll_sound {atoms : List TermMetaId}
    (hat : ∀ m ∈ atoms, IsAtomNorm T (tv m)) :
    ∀ (c : List (SumLevel Sig.toGTermSignature)) (ps : List Sig.GTermPattern), Law T.normTerm c →
      ∀ w ∈ keptNamesAll T atoms c ps, ∃ p ∈ ps, isName (T.normTerm (w.eval tv)) = true ∧
        T.normTerm (w.eval tv) ∈ kept c (T.normTerm (p.eval tv))
  | _, [], _, w, hw => by simp [keptNamesAll] at hw
  | c, a :: as, hlaw, w, hw => by
      simp only [keptNamesAll, List.mem_append] at hw
      rcases hw with hw | hw
      · exact ⟨a, by simp, keptNames_sound hat c a hlaw w hw⟩
      · obtain ⟨p, hp, h⟩ := keptNamesAll_sound hat c as hlaw w hw
        exact ⟨p, by simp [hp], h⟩

/-- `keptNames_sound` at the `i`-th pattern. -/
theorem keptNamesAt_sound {atoms : List TermMetaId}
    (hat : ∀ m ∈ atoms, IsAtomNorm T (tv m)) :
    ∀ (c : List (SumLevel Sig.toGTermSignature)) (i : Nat) (ps : List Sig.GTermPattern),
      Law T.normTerm c → ∀ w ∈ keptNamesAt T atoms c i ps, ∃ p, ps[i]? = some p ∧
        isName (T.normTerm (w.eval tv)) = true ∧
          T.normTerm (w.eval tv) ∈ kept c (T.normTerm (p.eval tv))
  | _, _, [], _, w, hw => by simp [keptNamesAt] at hw
  | c, 0, a :: _, hlaw, w, hw => ⟨a, rfl, keptNames_sound hat c a hlaw w hw⟩
  | c, i + 1, _ :: as, hlaw, w, hw => keptNamesAt_sound hat c i as hlaw w hw

end

/-- A closed pattern: the chain reads in its normal form what it reads in that of its value at
any valuation. -/
theorem noNames_closed {c : List (SumLevel Sig.toGTermSignature)} {q : Sig.GTermPattern}
    (hq : q.metas.isEmpty = true)
    (h : (kept c (T.normTerm (q.eval fun _ => .const ""))).all (!isName ·) = true) :
    ∀ a, isName a = true → a ∉ kept c (T.normTerm (q.eval tv)) := by
  intro a ha hk
  rw [GTermPattern.eval_congr q (tv₂ := fun _ => .const "") fun m hm => by
    simp [List.isEmpty_iff.mp hq] at hm] at hk
  have := List.all_eq_true.mp h a hk
  simp [ha] at this

mutual

/-- **What `noNames` accepts reads no name** at any valuation. -/
theorem noNames_sound :
    ∀ (c : List (SumLevel Sig.toGTermSignature)) (q : Sig.GTermPattern), noNames T c q = true →
      ∀ a, isName a = true → a ∉ kept c (T.normTerm (q.eval tv))
  | [], _, _, a, _, hk => by simp [kept] at hk
  | L :: Ls, .fresh n, h, a, ha, hk => by
      simp only [noNames, GTerm.metas, List.isEmpty_nil, ↓reduceIte] at h
      exact noNames_closed T rfl h a ha hk
  | L :: Ls, .const s, h, a, ha, hk => by
      simp only [noNames, GTerm.metas, List.isEmpty_nil, ↓reduceIte] at h
      exact noNames_closed T rfl h a ha hk
  | L :: Ls, .metaVar m, h, a, ha, hk => by
      simp [noNames, GTerm.metas] at h
  | L :: Ls, .func g args, h, a, ha, hk => by
      simp only [noNames] at h
      split at h
      · exact noNames_closed T (by assumption) h a ha hk
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
        obtain ⟨⟨⟨hs, hu⟩, hsp⟩, hin⟩ := h
        rw [normTerm_splitsArgs T hsp, mem_kept_atom (fun h => hs h.1) hu ha] at hk
        obtain ⟨i, hi, v, hv, hkv⟩ := hk
        rw [hi] at hin
        simp only [decide_true, ↓reduceIte] at hin
        rw [List.getElem?_map] at hv
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact noNamesAt_sound Ls i args hin p hp a ha hkv

/-- `noNames_sound` at the `i`-th pattern. -/
theorem noNamesAt_sound :
    ∀ (c : List (SumLevel Sig.toGTermSignature)) (i : Nat) (ps : List Sig.GTermPattern),
      noNamesAt T c i ps = true → ∀ p, ps[i]? = some p →
        ∀ a, isName a = true → a ∉ kept c (T.normTerm (p.eval tv))
  | _, _, [], _, p, hp => by simp at hp
  | c, 0, a :: _, h, p, hp => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      exact noNames_sound c _ h
  | c, i + 1, _ :: as, h, p, hp => noNamesAt_sound c i as h p (by simpa using hp)

end

/-- **The closer is sound** (`sumAtomClash`): no valuation realizes a context it refutes.  A name
one side keeps is one the chain reads in its normal form, by the carrier's law of its sums
(`keptNames_sound`), and the equation's sides have one normal form, in which the chain reads no
name (`noNames_sound`). -/
theorem sumAtomClash_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (h : sumAtomClash registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  unfold sumAtomClash at h
  dsimp only at h
  split at h
  · cases h
  have hdefs := ctxDefs_sound registry henv
  have hres := resolveN_sound registry.theory tv hdefs ((ctxDefs registry.theory ctx).length + 1)
  have hat := closeUnderDefs_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx).length + 1) (IsAtomNorm registry.theory)
    (fun a b hab h => by unfold IsAtomNorm at h ⊢; rwa [← hab]) (atomMetas_sound registry henv)
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  obtain ⟨e, he, c, hc, h⟩ := h
  have heq := ctxEqPairs_sound registry henv e he
  have hlaw := registry.theory.sums_sound c hc
  have key : ∀ l r : Sig.GTermPattern,
      registry.theory.normTerm (l.eval tv) = registry.theory.normTerm (r.eval tv) →
      keptNames registry.theory (closeUnderDefs (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) (atomMetas ctx)) c
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l) ≠ [] →
      noNames registry.theory c
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) r) = true →
      False := by
    intro l r hlr hl hr
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hl
    obtain ⟨hn, hk⟩ := keptNames_sound registry.theory hat c _ hlaw w hw
    rw [hres, hlr, ← hres] at hk
    exact noNames_sound registry.theory c _ hr _ hn hk
  rcases h with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact key _ _ heq hl hr
  · exact key _ _ heq.symm hr hl

end Tamalean.Metatheory.Refutation.Checker
