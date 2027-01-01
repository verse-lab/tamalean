module

import Tamalean.Metatheory.Search.Invariant.EvalGuardSim
import Tamalean.Metatheory.Proof.Checker.InstantiateSound
public import Tamalean.Metatheory.Search.Invariant.GuardSim
public import Tamalean.Metatheory.Normalized.TraceEvalDecided
public import Tamalean.Metatheory.Normalized.FormulaInstSound

/-!
# What the check reads of a universal survives a renaming of its variables

An instance whose substitution would capture a variable first renames the disjunct's variables by
injective maps (`NNFFormula.substApart`).  The check reads a universal (`guardedOf`) by comparing
its variables with its binders, so a renaming by injective maps renames what it reads
(`guardedOf_mapVars`), and the universals of a formula stay ones the check decides
(`universalsDecided_mapVars`).  With `universalsDecided_subst`, an instance with its binders
renamed apart keeps them decided (`universalsDecided_substApart`).  The witness evaluator's
guards compare variables the same way (`decidesB_mapVars`, `decidesB_substApart`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

section

variable {f : TermMetaId → TermMetaId} {g : TimeMetaId → TimeMetaId}

/-- Rename the variables of an action guard. -/
@[expose] def renameGuard (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId)
    (q : GActionPattern Sig × TimeMetaId) : GActionPattern Sig × TimeMetaId :=
  (q.1.subst fun m => .metaVar (f m), g q.2)

end
end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section
variable {f : TermMetaId → TermMetaId} {g : TimeMetaId → TimeMetaId}

/-- Rename the variables of a guarded universal. -/
@[expose] def Guarded.mapVars (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId)
    (G : Guarded Sig) : Guarded Sig :=
  ⟨G.xs.map f, G.is.map g, G.guards.map (renameGuard f g), G.eqs.map (·.mapVars f g)⟩

end
end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section
variable {f : TermMetaId → TermMetaId} {g : TimeMetaId → TimeMetaId}

theorem peelAllAux_mapVars :
    ∀ (φ : NNFFormula Sig) (X : List TermMetaId) (I : List TimeMetaId),
      (φ.mapVars f g).peelAllAux (X.map f) (I.map g) =
        ((φ.peelAllAux X I).1.map f, (φ.peelAllAux X I).2.1.map g,
          (φ.peelAllAux X I).2.2.mapVars f g)
  | .allM .msg x b, X, I => by
      simp only [NNFFormula.mapVars, NNFFormula.peelAllAux]
      exact peelAllAux_mapVars b (x :: X) I
  | .allT i b, X, I => by
      simp only [NNFFormula.mapVars, NNFFormula.peelAllAux]
      exact peelAllAux_mapVars b X (i :: I)
  | .allM .fresh _ _, _, _ | .allM .pub _ _, _, _ | .tt, _, _ | .ff, _, _ | .atom _ _, _, _
  | .and _ _, _, _ | .or _ _, _, _ | .exM _ _ _, _, _ | .exT _ _, _, _ => rfl

theorem disjuncts_mapVars :
    ∀ φ : NNFFormula Sig, (φ.mapVars f g).disjuncts = φ.disjuncts.map (·.mapVars f g)
  | .or l r => by
      simp only [NNFFormula.mapVars, NNFFormula.disjuncts, List.map_append,
        disjuncts_mapVars l, disjuncts_mapVars r]
  | .tt | .ff | .atom _ _ | .and _ _ | .allM _ _ _ | .exM _ _ _ | .allT _ _ | .exT _ _ => rfl

theorem gSplit_mapVars (φ : NNFFormula Sig) :
    gSplit (φ.mapVars f g) =
      ((gSplit φ).1.map (·.mapVars f g), (gSplit φ).2.map (·.mapVars f g)) := by
  cases φ with
  | or l r => simp [gSplit, NNFFormula.mapVars, disjuncts_mapVars]
  | _ => rfl

theorem contains_map {α : Type} [DecidableEq α] {h : α → α} (hh : Function.Injective h)
    (l : List α) (x : α) : (l.map h).contains (h x) = l.contains x := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map_of_injective hh]

theorem gGuard_mapVars (hg : Function.Injective g) (I : List TimeMetaId) (d : NNFFormula Sig) :
    gGuard (I.map g) (d.mapVars f g) = (gGuard I d).map (renameGuard f g) := by
  cases d with
  | atom b a =>
      cases b with
      | true => rfl
      | false =>
          cases a with
          | action A i =>
              simp only [NNFFormula.mapVars, FormulaAtom.mapVars, gGuard, contains_map hg]
              split <;> rfl
          | _ => rfl
  | _ => rfl

theorem gGuards_mapVars (hg : Function.Injective g) (I : List TimeMetaId)
    (ds : List (NNFFormula Sig)) :
    gGuards (I.map g) (ds.map (·.mapVars f g)) = (gGuards I ds).map (renameGuard f g) := by
  simp only [gGuards, List.filterMap_map, List.map_filterMap]
  congr 1
  funext d
  exact gGuard_mapVars hg I d

theorem negEqAtom?_mapVars :
    ∀ ds : List (NNFFormula Sig),
      (ds.map (·.mapVars f g)).filterMap negEqAtom? =
        (ds.filterMap negEqAtom?).map (·.mapVars f g)
  | [] => rfl
  | d :: ds => by
      simp only [List.map_cons, List.filterMap_cons, negEqAtom?_mapVars ds]
      cases d with
      | atom b a => cases b <;> cases a <;> rfl
      | _ => rfl

theorem any_contains_map {α : Type} [DecidableEq α] {h : α → α} (hh : Function.Injective h)
    (s ug : List α) : (s.map h).any (ug.map h).contains = s.any ug.contains := by
  simp only [List.any_map, Function.comp_def, contains_map hh]

theorem filter_contains_map {α : Type} [DecidableEq α] {h : α → α} (hh : Function.Injective h)
    (ug t : List α) :
    (ug.map h).filter (!(t.map h).contains ·) = (ug.filter (!t.contains ·)).map h := by
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun y _ => by simp only [Function.comp, contains_map hh]

theorem remainingUnguarded_map {α : Type} [DecidableEq α] {h : α → α}
    (hh : Function.Injective h) :
    ∀ (ug : List α) (ps : List (List α × List α)),
      remainingUnguarded (ug.map h) (ps.map fun p => (p.1.map h, p.2.map h)) =
        (remainingUnguarded ug ps).map h
  | _, [] => rfl
  | ug, (s, t) :: ps => by
      rw [List.map_cons, remainingUnguarded_cons, remainingUnguarded_cons]
      have : ruStep (ug.map h) (s.map h, t.map h) = (ruStep ug (s, t)).map h := by
        simp only [ruStep, any_contains_map hh, filter_contains_map hh]
        split
        · rfl
        · split <;> rfl
      rw [this]
      exact remainingUnguarded_map hh _ ps

theorem mPairs_mapVars (eqs : List (FormulaAtom Sig)) :
    mPairs (eqs.map (·.mapVars f g)) = (mPairs eqs).map fun p => (p.1.map f, p.2.map f) := by
  simp only [mPairs, List.filterMap_map, List.map_filterMap]
  congr 1
  funext e
  cases e <;> simp [FormulaAtom.mapVars, GTermPattern.metas_rename]

theorem tPairs_mapVars (eqs : List (FormulaAtom Sig)) :
    tPairs (eqs.map (·.mapVars f g)) = (tPairs eqs).map fun p => (p.1.map g, p.2.map g) := by
  simp only [tPairs, List.filterMap_map, List.map_filterMap]
  congr 1
  funext e
  cases e <;> simp [FormulaAtom.mapVars]

theorem unguardedAfterEqs_mapVars (hf : Function.Injective f) (hg : Function.Injective g)
    (ugM : List TermMetaId) (ugT : List TimeMetaId) (eqs : List (FormulaAtom Sig)) :
    unguardedAfterEqs (ugM.map f) (ugT.map g) (eqs.map (·.mapVars f g)) =
      ((unguardedAfterEqs ugM ugT eqs).1.map f, (unguardedAfterEqs ugM ugT eqs).2.map g) := by
  rw [unguardedAfterEqs_eq', unguardedAfterEqs_eq', mPairs_mapVars, tPairs_mapVars,
    remainingUnguarded_map hf, remainingUnguarded_map hg]

theorem bindingEqs_mapVars (hf : Function.Injective f) (hg : Function.Injective g) :
    ∀ (ugM : List TermMetaId) (ugT : List TimeMetaId) (eqs : List (FormulaAtom Sig)),
      bindingEqs (ugM.map f) (ugT.map g) (eqs.map (·.mapVars f g)) =
        ((bindingEqs ugM ugT eqs).1.map (·.mapVars f g), (bindingEqs ugM ugT eqs).2.1.map f,
          (bindingEqs ugM ugT eqs).2.2.map g)
  | _, _, [] => rfl
  | ugM, ugT, e :: es => by
      have hU := unguardedAfterEqs_mapVars hf hg ugM ugT [e]
      simp only [List.map_cons, List.map_nil] at hU
      simp only [List.map_cons, bindingEqs, hU, List.length_map]
      split
      · rw [bindingEqs_mapVars hf hg _ _ es]; rfl
      · exact bindingEqs_mapVars hf hg ugM ugT es

theorem ugM_mapVars (hf : Function.Injective f) (X : List TermMetaId)
    (gs : List (GActionPattern Sig × TimeMetaId)) :
    (X.map f).filter (fun x => !(gs.map (renameGuard f g)).any fun (G, _) => G.metas.contains x) =
      (X.filter fun x => !gs.any fun (G, _) => G.metas.contains x).map f := by
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp only [Function.comp_def, List.any_map, renameGuard, GActionPattern.metas_rename,
    contains_map hf]

theorem ugT_mapVars (hg : Function.Injective g) (I : List TimeMetaId)
    (gs : List (GActionPattern Sig × TimeMetaId)) :
    (I.map g).filter (fun i => !(gs.map (renameGuard f g)).any fun (_, j) => j == i) =
      (I.filter fun i => !gs.any fun (_, j) => j == i).map g := by
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun i _ => ?_
  have hbeq : ∀ a b : TimeMetaId, (g a == g b) = (a == b) := fun a b => by
    by_cases h : a = b <;> simp [h, hg.eq_iff]
  simp only [Function.comp_def, List.any_map, renameGuard, hbeq]

theorem gAssemble_mapVars (hf : Function.Injective f) (hg : Function.Injective g)
    (X : List TermMetaId) (I : List TimeMetaId) (gs : List (GActionPattern Sig × TimeMetaId))
    (sp : List (NNFFormula Sig) × List (NNFFormula Sig)) :
    gAssemble (X.map f) (I.map g) (gs.map (renameGuard f g))
        (sp.1.map (·.mapVars f g), sp.2.map (·.mapVars f g)) =
      (gAssemble X I gs sp).map (Guarded.mapVars f g) := by
  obtain ⟨ante, rest⟩ := sp
  simp only [gAssemble]
  rw [ugM_mapVars hf, ugT_mapVars hg, negEqAtom?_mapVars, negEqAtom?_mapVars,
    unguardedAfterEqs_mapVars hf hg]
  generalize unguardedAfterEqs (X.filter fun x => !gs.any fun (G, _) => G.metas.contains x)
    (I.filter fun i => !gs.any fun (_, j) => j == i) (ante.filterMap negEqAtom?) = U
  obtain ⟨uM, uT⟩ := U
  dsimp only
  rw [bindingEqs_mapVars hf hg]
  generalize bindingEqs uM uT (rest.filterMap negEqAtom?) = B
  obtain ⟨gsR, vM, vT⟩ := B
  simp only [← List.map_append, List.isEmpty_map]
  split
  · rfl
  · split
    · rfl
    · rfl

/-- **A renaming by injective maps renames what the check reads of a universal.** -/
theorem guardedOf_mapVars (hf : Function.Injective f) (hg : Function.Injective g)
    (φ : NNFFormula Sig) :
    guardedOf (φ.mapVars f g) = (guardedOf φ).map (Guarded.mapVars f g) := by
  generalize hP : φ.peelAll = P
  obtain ⟨X, I, B⟩ := P
  have hQ : (φ.mapVars f g).peelAll = (X.map f, I.map g, B.mapVars f g) := by
    have := peelAllAux_mapVars (f := f) (g := g) φ [] []
    simp only [List.map_nil] at this
    simp only [NNFFormula.peelAll] at hP ⊢
    rw [this, hP]
  rw [guardedOf_eq φ hP, guardedOf_eq _ hQ, List.isEmpty_map, List.isEmpty_map]
  split
  · rfl
  · rw [disjuncts_mapVars, gGuards_mapVars hg, gSplit_mapVars, gAssemble_mapVars hf hg]

theorem adjShape_mapVars {φ : NNFFormula Sig} (h : AdjShape (φ.mapVars f g)) : AdjShape φ := by
  obtain ⟨k, a, k', k'', b, h⟩ := h
  cases φ with
  | allT i B =>
      cases B with
      | or l r =>
          cases l with
          | atom b1 a1 =>
              cases r with
              | atom b2 a2 =>
                  cases a1 with
                  | tLt =>
                      cases a2 with
                      | tLt =>
                          simp only [NNFFormula.mapVars, FormulaAtom.mapVars, NNFFormula.allT.injEq,
                            NNFFormula.or.injEq, NNFFormula.atom.injEq] at h
                          obtain ⟨-, ⟨rfl, -⟩, ⟨rfl, -⟩⟩ := h
                          exact ⟨_, _, _, _, _, rfl⟩
                      | _ => simp [NNFFormula.mapVars, FormulaAtom.mapVars] at h
                  | _ => simp [NNFFormula.mapVars, FormulaAtom.mapVars] at h
              | _ => simp [NNFFormula.mapVars] at h
          | _ => simp [NNFFormula.mapVars] at h
      | _ => simp [NNFFormula.mapVars] at h
  | _ => simp [NNFFormula.mapVars] at h

theorem isAdjacency_mapVars (hg : Function.Injective g) (φ : NNFFormula Sig) :
    SolvedForm.isAdjacency (φ.mapVars f g) = SolvedForm.isAdjacency φ := by
  by_cases hφ : AdjShape φ
  · obtain ⟨k, a, k', k'', b, rfl⟩ := hφ
    simp only [NNFFormula.mapVars, FormulaAtom.mapVars, isAdjacency_shape, hg.eq_iff, ne_eq]
  · rw [isAdjacency_eq_false hφ, isAdjacency_eq_false fun h => hφ (adjShape_mapVars h)]

theorem guardKind_rename (A : GActionPattern Sig) :
    guardKind (A.subst fun m => .metaVar (f m)) = guardKind A := by
  cases A <;> rfl

theorem universalDecided_mapVars (hf : Function.Injective f) (hg : Function.Injective g)
    (φ : NNFFormula Sig) : universalDecided (φ.mapVars f g) = universalDecided φ := by
  rw [universalDecided_eq_match, universalDecided_eq_match, guardedOf_mapVars hf hg]
  cases guardedOf φ with
  | none => exact isAdjacency_mapVars hg φ
  | some G =>
      simp only [Option.map_some, guardsOK, Guarded.mapVars, List.all_map, Function.comp_def,
        renameGuard, guardKind_rename]

/-- **A renaming by injective maps keeps the universals of a formula ones the check decides.** -/
theorem universalsDecided_mapVars (hf : Function.Injective f) (hg : Function.Injective g) :
    ∀ (b : Bool) (φ : NNFFormula Sig),
      universalsDecided b (φ.mapVars f g) = universalsDecided b φ
  | _, .tt | _, .ff | _, .atom _ _ => rfl
  | _, .and l r | _, .or l r => by
      simp only [NNFFormula.mapVars, universalsDecided, universalsDecided_mapVars hf hg _ l,
        universalsDecided_mapVars hf hg _ r]
  | _, .exM _ _ b | _, .exT _ b => by
      simp only [NNFFormula.mapVars, universalsDecided, universalsDecided_mapVars hf hg _ b]
  | p, .allM s x b => by
      have := universalDecided_mapVars hf hg (.allM s x b)
      simp only [NNFFormula.mapVars] at this
      simp only [NNFFormula.mapVars, universalsDecided, universalsDecided_mapVars hf hg _ b, this]
  | p, .allT i b => by
      have := universalDecided_mapVars hf hg (.allT i b)
      simp only [NNFFormula.mapVars] at this
      simp only [NNFFormula.mapVars, universalsDecided, universalsDecided_mapVars hf hg _ b, this]

end

/-- **Substitution with the binders renamed apart keeps the universals of a formula ones the
check decides.** -/
theorem universalsDecided_substApart (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (φ : NNFFormula Sig) (b : Bool) :
    universalsDecided b (φ.substApart σ ρ) = universalsDecided b φ := by
  obtain ⟨f, g, τ, ρ', hf, hg, he, hc, -⟩ := NNFFormula.substApart_eq σ ρ φ
  rw [he, universalsDecided_subst hc, universalsDecided_mapVars hf hg]

/-! ## The witness evaluator's guards -/

open Tamalean.Metatheory.TraceEval Tamalean.Engine.TraceEval

section

variable {f : TermMetaId → TermMetaId} {g : TimeMetaId → TimeMetaId}

theorem argwisePath?_rename_isSome {TSig : GTermSignature} [Destructors TSig] (arg : TSig.FunSym → Bool)
    {h : TermMetaId → TermMetaId} (hh : Function.Injective h) (x : TermMetaId) :
    ∀ P : GTermPattern TSig, (argwisePath? arg (h x) (P.subst fun m => .metaVar (h m))).isSome =
      (argwisePath? arg x P).isSome := by
  intro P
  induction P using GTermPattern.inductionOn with
  | metaVar y =>
      rw [GTermPattern.subst_metaVar, argwisePath?_metaVar_isSome, argwisePath?_metaVar_isSome]
      simp only [hh.eq_iff]
  | fresh _ | const _ => rfl
  | func fn args ih =>
      rw [GTermPattern.subst_func, argwisePath?_func_isSome, argwisePath?_func_isSome,
        List.any_map]
      congr 1
      exact any_congr_mem fun a ha => ih a ha

theorem actionPath?_rename_isSome (arg : Sig.FunSym → Bool) (hf : Function.Injective f)
    (x : TermMetaId) (A : GActionPattern Sig) :
    (actionPath? arg (f x) (A.subst fun m => .metaVar (f m))).isSome =
      (actionPath? arg x A).isSome := by
  cases A with
  | Fresh t | K t | KU t =>
      simp only [GAction.subst, actionPath?_isSome]
      exact argwisePath?_rename_isSome arg hf x t
  | ProtoAction a args =>
      simp only [GAction.subst, actionPath?_isSome, List.any_map]
      exact any_congr_mem fun t _ => argwisePath?_rename_isSome arg hf x t

theorem fixedB_rename (hf : Function.Injective f) (x : TermMetaId) (bound : List TermMetaId)
    (s : Sig.GTermPattern) :
    fixedB (f x) (bound.map f) (s.subst fun m => .metaVar (f m)) = fixedB x bound s := by
  have hne : ∀ a b : TermMetaId, (f a != f b) = (a != b) := fun a b =>
    Bool.eq_iff_iff.mpr (by simp only [bne_iff_ne, ne_eq, hf.eq_iff])
  simp only [fixedB, GTermPattern.metas_rename, List.all_map, Function.comp_def, contains_map hf,
    hne]

theorem eqGuard_rename_isSome (T : GTheory Sig) (hf : Function.Injective f) (x : TermMetaId)
    (bound : List TermMetaId) (a b : Sig.GTermPattern) :
    (eqGuard T (f x) (bound.map f) (a.subst fun m => .metaVar (f m))
        (b.subst fun m => .metaVar (f m))).isSome = (eqGuard T x bound a b).isSome := by
  rw [eqGuard_isSome, eqGuard_isSome, argwisePath?_rename_isSome _ hf,
    argwisePath?_rename_isSome _ hf, fixedB_rename hf, fixedB_rename hf]

theorem tEqGuard_rename_isSome (hg : Function.Injective g) (i : TimeMetaId)
    (bound : List TimeMetaId) (a b : TimeMetaId) :
    (tEqGuard (Sig := Sig) (g i) (bound.map g) (g a) (g b)).isSome =
      (tEqGuard (Sig := Sig) i bound a b).isSome := by
  rw [tEqGuard_isSome, tEqGuard_isSome]
  simp only [hg.eq_iff, ne_eq, List.mem_map_of_injective hg]

variable (T : GTheory Sig)

theorem posGuards_mapVars (hf : Function.Injective f) :
    ∀ (φ : NNFFormula Sig) (x : TermMetaId) (bound : List TermMetaId),
      (posGuards T (f x) (bound.map f) (φ.mapVars f g)).isSome =
        (posGuards T x bound φ).isSome := by
  intro φ
  induction φ with
  | tt | ff => intros; rfl
  | atom b a =>
      intro x bound
      cases b with
      | false => cases a <;> rfl
      | true =>
          cases a with
          | action A i =>
              simp only [NNFFormula.mapVars, FormulaAtom.mapVars, posGuards, Option.isSome_map]
              exact actionPath?_rename_isSome _ hf x A
          | mEq a b =>
              simp only [NNFFormula.mapVars, FormulaAtom.mapVars, posGuards]
              exact eqGuard_rename_isSome T hf x bound a b
          | _ => rfl
  | and l r ihl ihr =>
      intro x bound
      simp only [NNFFormula.mapVars, posGuards, preferGuards_isSome, ihl, ihr]
  | or l r ihl ihr =>
      intro x bound
      simp only [NNFFormula.mapVars, posGuards, bindAppend_isSome, ihl, ihr]
  | allM | allT => intros; rfl
  | exM s y b ih =>
      intro x bound
      simp only [NNFFormula.mapVars, posGuards, guardsUnder_isSome, hf.ne_iff, ← List.map_cons, ih]
  | exT i b ih =>
      intro x bound
      simp only [NNFFormula.mapVars, posGuards]
      exact ih x bound

theorem negGuards_mapVars (hf : Function.Injective f) :
    ∀ (φ : NNFFormula Sig) (x : TermMetaId) (bound : List TermMetaId),
      (negGuards T (f x) (bound.map f) (φ.mapVars f g)).isSome =
        (negGuards T x bound φ).isSome := by
  intro φ
  induction φ with
  | tt | ff => intros; rfl
  | atom b a =>
      intro x bound
      cases b with
      | true => cases a <;> rfl
      | false =>
          cases a with
          | action A i =>
              simp only [NNFFormula.mapVars, FormulaAtom.mapVars, negGuards, Option.isSome_map]
              exact actionPath?_rename_isSome _ hf x A
          | mEq a b =>
              simp only [NNFFormula.mapVars, FormulaAtom.mapVars, negGuards]
              exact eqGuard_rename_isSome T hf x bound a b
          | _ => rfl
  | and l r ihl ihr =>
      intro x bound
      simp only [NNFFormula.mapVars, negGuards, bindAppend_isSome, ihl, ihr]
  | or l r ihl ihr =>
      intro x bound
      simp only [NNFFormula.mapVars, negGuards, preferGuards_isSome, ihl, ihr]
  | exM | exT => intros; rfl
  | allM s y b ih =>
      intro x bound
      simp only [NNFFormula.mapVars, negGuards, guardsUnder_isSome, hf.ne_iff, ← List.map_cons, ih]
  | allT i b ih =>
      intro x bound
      simp only [NNFFormula.mapVars, negGuards]
      exact ih x bound

theorem posTimeGuards_mapVars (hg : Function.Injective g) :
    ∀ (φ : NNFFormula Sig) (i : TimeMetaId) (bound : List TimeMetaId),
      (posTimeGuards (g i) (bound.map g) (φ.mapVars f g)).isSome =
        (posTimeGuards i bound φ).isSome := by
  intro φ
  induction φ with
  | tt | ff => intros; rfl
  | atom b a =>
      intro i bound
      cases b with
      | false => cases a <;> rfl
      | true =>
          cases a with
          | action A j =>
              by_cases hj : j = i <;>
                simp [NNFFormula.mapVars, FormulaAtom.mapVars, posTimeGuards, hg.eq_iff, hj]
          | tEq a b =>
              simp only [NNFFormula.mapVars, FormulaAtom.mapVars, posTimeGuards]
              exact tEqGuard_rename_isSome hg i bound a b
          | _ => rfl
  | and l r ihl ihr =>
      intro i bound
      simp only [NNFFormula.mapVars, posTimeGuards, preferGuards_isSome, ihl, ihr]
  | or l r ihl ihr =>
      intro i bound
      simp only [NNFFormula.mapVars, posTimeGuards, bindAppend_isSome, ihl, ihr]
  | allM s y b ih =>
      intro i bound
      cases s with
      | msg => simp only [NNFFormula.mapVars, posTimeGuards]; exact ih i bound
      | fresh | pub => rfl
  | exM s y b ih =>
      intro i bound
      simp only [NNFFormula.mapVars, posTimeGuards]
      exact ih i bound
  | allT j b ih =>
      intro i bound
      simp only [NNFFormula.mapVars, posTimeGuards, hg.eq_iff, ← List.map_cons]
      split
      · rfl
      · exact ih i (j :: bound)
  | exT j b ih =>
      intro i bound
      simp only [NNFFormula.mapVars, posTimeGuards, guardsUnder_isSome, hg.ne_iff, ← List.map_cons,
        ih]

theorem negTimeGuards_mapVars (hg : Function.Injective g) :
    ∀ (φ : NNFFormula Sig) (i : TimeMetaId) (bound : List TimeMetaId),
      (negTimeGuards (g i) (bound.map g) (φ.mapVars f g)).isSome =
        (negTimeGuards i bound φ).isSome := by
  intro φ
  induction φ with
  | tt | ff => intros; rfl
  | atom b a =>
      intro i bound
      cases b with
      | true => cases a <;> rfl
      | false =>
          cases a with
          | action A j =>
              by_cases hj : j = i <;>
                simp [NNFFormula.mapVars, FormulaAtom.mapVars, negTimeGuards, hg.eq_iff, hj]
          | tEq a b =>
              simp only [NNFFormula.mapVars, FormulaAtom.mapVars, negTimeGuards]
              exact tEqGuard_rename_isSome hg i bound a b
          | _ => rfl
  | and l r ihl ihr =>
      intro i bound
      simp only [NNFFormula.mapVars, negTimeGuards, bindAppend_isSome, ihl, ihr]
  | or l r ihl ihr =>
      intro i bound
      simp only [NNFFormula.mapVars, negTimeGuards, preferGuards_isSome, ihl, ihr]
  | allM s y b ih =>
      intro i bound
      simp only [NNFFormula.mapVars, negTimeGuards]
      exact ih i bound
  | exM => intros; rfl
  | exT j b ih =>
      intro i bound
      simp only [NNFFormula.mapVars, negTimeGuards, hg.eq_iff, ← List.map_cons]
      split
      · rfl
      · exact ih i (j :: bound)
  | allT j b ih =>
      intro i bound
      simp only [NNFFormula.mapVars, negTimeGuards, guardsUnder_isSome, hg.ne_iff, ← List.map_cons,
        ih]

/-- **A renaming by injective maps keeps a formula one the evaluator decides.** -/
theorem decidesB_mapVars (hf : Function.Injective f) (hg : Function.Injective g) :
    ∀ φ : NNFFormula Sig, decidesB T (φ.mapVars f g) = decidesB T φ
  | .tt | .ff | .atom _ _ => rfl
  | .and l r | .or l r => by
      simp only [NNFFormula.mapVars, decidesB, decidesB_mapVars hf hg l,
        decidesB_mapVars hf hg r]
  | .exM _ x b => by
      have := posGuards_mapVars (g := g) T hf b x []
      simp only [List.map_nil] at this
      simp only [NNFFormula.mapVars, decidesB, decidesB_mapVars hf hg b, this]
  | .allM _ x b => by
      have := negGuards_mapVars (g := g) T hf b x []
      simp only [List.map_nil] at this
      simp only [NNFFormula.mapVars, decidesB, decidesB_mapVars hf hg b, this]
  | .exT i b => by
      have := posTimeGuards_mapVars (f := f) hg b i []
      simp only [List.map_nil] at this
      simp only [NNFFormula.mapVars, decidesB, decidesB_mapVars hf hg b, this]
  | .allT i b => by
      have := negTimeGuards_mapVars (f := f) hg b i []
      simp only [List.map_nil] at this
      simp only [NNFFormula.mapVars, decidesB, decidesB_mapVars hf hg b, this]

end

/-- **Substitution with the binders renamed apart keeps a formula one the evaluator decides.** -/
theorem decidesB_substApart (T : GTheory Sig) (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (φ : NNFFormula Sig) :
    decidesB T (φ.substApart σ ρ) = decidesB T φ := by
  obtain ⟨f, g, τ, ρ', hf, hg, he, hc, -⟩ := NNFFormula.substApart_eq σ ρ φ
  rw [he, decidesB_subst hc, decidesB_mapVars T hf hg]

end Tamalean.Metatheory.Refutation.Search
