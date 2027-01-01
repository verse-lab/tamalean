module

public import Tamalean.Metatheory.Search.Invariant.Pieces
import Tamalean.Metatheory.Proof.Uniqueness.InjectiveMonoSound
import Tamalean.Metatheory.Proof.Checker.KdChainsSound
import Tamalean.Metatheory.Proof.Checker.NodeEqSound
import Tamalean.Metatheory.Proof.Checker.RedundancyCheckerSound
import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
import Tamalean.Metatheory.Proof.Constraints.AtomPartitionSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
import Tamalean.Metatheory.Search.CaseSupply
import Tamalean.Metatheory.Search.ReachedSound
import Tamalean.Metatheory.Proof.Checker.SubstituteSound
import Tamalean.Metatheory.Search.Invariant.Opened

/-!
# Every case of a reduction, as pieces

One lemma per checker, its **decomposition**: every case it returns is pieces in front of the
context, each fitting (`Decomposed`), or for the substitution of a definition a rewrite of the
whole context (`Rewritten`).  The split of an equation by the variants of a table puts a variant's
equations and normal-form conditions in front (`variants_decomposition`), the marking of a
construction node one normal-form condition (`constructionNormal_decomposition`), and the split
of two atoms of a group equation their equations or their negated equation
(`splitGroupAtoms_decomposition`).  The four reductions of an equational theory that replace a
constraint are replacements (`Replaced`,
`Invariant/Replacements.lean`), which also gathers the decompositions into one for every
reduction (`checkReductionFromR_decomposition`).  Each case is as the checker writes it, what it
adds in normal form.  An invariant that every piece, the substitution and the replacements keep,
and that is kept respelled (`LocalInv.Respells`), is then kept by every reduction the checker
accepts (`checkReductionFromG_holds`) and holds of every context it reaches from a seed it holds
of (`Reached.holds`), over every carrier.

The decompositions unfold each checker once; no invariant unfolds one.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Lists of pieces -/

section Lists

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [RegistryEvidence registry]
  {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig}

/-- **The one case that adds `X`**, built of the pieces `ps`. -/
theorem Decomposed.single {X : Ctx Sig} (ps : List (Piece Sig))
    (hX : ps.flatMap (·.denote registry) = X)
    (hps : ∀ p ∈ ps, p.Fits registry sources next ctx (X ++ ctx)) :
    ∀ c ∈ [next.case registry.theory X ctx], Decomposed registry sources next ctx c := by
  intro c hc
  rw [List.mem_singleton.mp hc]
  subst hX
  exact ⟨ps, rfl, hps⟩

/-- **The one case that adds `X`**, built of the one piece `p`. -/
theorem Decomposed.one {X : Ctx Sig} (p : Piece Sig) (hX : p.denote registry = X)
    (hp : p.Fits registry sources next ctx (X ++ ctx)) :
    ∀ c ∈ [next.case registry.theory X ctx], Decomposed registry sources next ctx c :=
  .single [p] (by rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hX]) fun q hq => by
    rw [List.mem_singleton.mp hq]
    exact hp

/-- A body is among what `withExploit` adds with it. -/
theorem subset_withExploit (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (body : Ctx Sig) (base : Nat) : body ⊆ withExploit registry body base := by
  unfold withExploit
  split
  · exact List.subset_append_left _ _
  · exact List.Subset.refl _

/-- The node of a step's record is among what `withExploit` adds with it. -/
theorem node_mem_withExploit_stepRecord (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (lr : GLawfulProtocolRule Sig) (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId)
    (base : Nat) :
    Constraint.node d (Node.ofSubst lr σ) ∈ withExploit registry (stepRecord lr σ d) base := by
  simp [withExploit, stepRecord]

/-- Pieces of one constraint each. -/
theorem flatMap_map_denote {α : Type} (L : List α) (f : α → Piece Sig) (g : α → Constraint Sig)
    (h : ∀ a, (f a).denote registry = [g a]) :
    (L.map f).flatMap (·.denote registry) = L.map g := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [h, ih]

/-- The constraints of the eager splitting are the `KU` of each argument logged at its slot, before
`#j`. -/
theorem kuImplicitAdded_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (c : Nat)
    (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), kuImplicitAdded c j k as =
      ((as.zipIdx k).map fun ai => Piece.logged ai.1 ⟨c + ai.2⟩ j).flatMap (·.denote registry)
  | _, [] => rfl
  | k, a :: as => by
      simp only [kuImplicitAdded, List.zipIdx_cons, List.map_cons, List.flatMap_cons,
        Piece.denote, kuImplicitAdded_eq registry c j (k + 1) as]
      rfl

theorem fits_logged {c : Nat} {j : TimeMetaId} {as : List Sig.GTermPattern} {w : Sig.GTermPattern}
    {C : Ctx Sig} (hc : next.slot ≤ c) (hw : KULoggedAt registry ctx w j)
    (has : ∀ a ∈ as, (∃ f bs, w = .func f bs ∧ a ∈ bs) ∨ (∃ u, a ∈ unionPatternParts u w) ∨
      ∃ G : SymbolGroup Sig.toGTermSignature, a ∈ G.atomsP w) :
    ∀ p ∈ (as.zipIdx 0).map (fun ai => Piece.logged ai.1 ⟨c + ai.2⟩ j),
      p.Fits registry sources next ctx C := by
  intro p hp
  obtain ⟨⟨a, i⟩, hai, rfl⟩ := List.mem_map.mp hp
  have ha : a ∈ as := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hai)
  exact ⟨Nat.le_trans hc (Nat.le_add_right _ _), w, hw, has a ha⟩

/-- The `coerce` step `kdBeforeKu` adds, as pieces. -/
def coercePieces (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (Sig.FunSym × Nat))
    (t : Sig.GTermPattern) (j : TimeMetaId) : List (Piece Sig) :=
  if nonTransparentHead registry heads t then [.coerce t j] else []

theorem flatMap_coercePieces (heads : List (Sig.FunSym × Nat)) (t : Sig.GTermPattern)
    (j : TimeMetaId) :
    (coercePieces registry heads t j).flatMap (·.denote registry) =
      coerceAtSlot registry heads t j := by
  unfold coercePieces coerceAtSlot
  split <;> rfl

theorem fits_coercePieces {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId} {C : Ctx Sig} (h : KULoggedAt registry ctx t j) :
    ∀ p ∈ coercePieces registry heads t j, p.Fits registry sources next ctx C := by
  unfold coercePieces
  split
  · intro p hp
    rw [List.mem_singleton.mp hp]
    exact h
  · exact fun _ hp => absurd hp List.not_mem_nil

/-- The record of a step of `irecv` that receives `?off`, as the record of the instance of no
binding renamed above `off`: its one premise, an `Out`, is not exploited. -/
theorem denote_recorded_irecv (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (off : Nat) (d : TimeMetaId) (base : Nat) :
    (Piece.recorded (AttackerRules.irecv Sig) ([], []) off d base).denote registry =
      stepRecord (AttackerRules.irecv Sig) (fun _ => .metaVar ⟨off⟩) d := by
  have hn : Node.ofSubst (AttackerRules.irecv Sig) (Bindings.toSubstOffset ([] : Bindings Sig) off) =
      Node.ofSubst (AttackerRules.irecv Sig) fun _ => .metaVar ⟨off⟩ := by
    simp [Node.ofSubst, Node.paramCeil, AttackerRules.irecv, Bindings.toSubstOffset]
    rfl
  show withExploit registry (stepRecord _ (Bindings.toSubstOffset [] off) d) base ++
    Unified.equations ([], []) off = _
  rw [stepRecord, stepRecord, hn]
  rfl

end Lists

/-! ## The decomposition of each reduction -/

section Checkers

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
  {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem freshUnique_decomposition {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkFreshUniqueReduction at h
  split at h
  · cases h
  · cases h
    refine .single ((freshPairs registry ctx n).map fun p => Piece.same p.1 p.2)
      (flatMap_map_denote _ _ _ fun _ => rfl) fun p hp => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    trivial

theorem splitEq_decomposition {a b : TermMetaId}
    (h : checkSplitEqReduction registry.theory next ctx a b = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    have hn : ∀ (b' : Bool) (C : Ctx Sig), Piece.Fits registry sources next ctx C
        (.eqs b' [(.metaVar a, .metaVar b)]) := fun _ _ =>
      .names (by simp)
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Decomposed.one (.eqs true [(.metaVar a, .metaVar b)]) rfl (hn true _) _
        List.mem_cons_self
    · exact Decomposed.one (.eqs false [(.metaVar a, .metaVar b)]) rfl (hn false _) _
        List.mem_cons_self

theorem consumerCollide_decomposition {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals cases h
  exact .one (.same _ _) rfl trivial

theorem splitAtoms_decomposition {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkSplitAtomsReduction at h
  split at h
  · rename_i hmem
    dsimp only at h
    split at h
    · rename_i tbl As hfa
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.any_eq_true, decide_eq_true_eq] at hmem
      obtain ⟨_, hp, rfl⟩ := hmem
      intro c hc
      obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
      have hnm : ∀ m, (∃ y, nameOf tbl m = .metaVar y) ∨
          nameOf tbl m ∈ patNames (afterDefs registry.theory ctx l) ++
            patNames (afterDefs registry.theory ctx r) := by
        intro m
        rcases nameOf_cases (tbl := tbl) (m := m) with h | ⟨e, he, h⟩
        · exact .inl ⟨m, h⟩
        · exact .inr (h ▸ fittingAssignments_tbl hfa e he)
      unfold assignmentBranch
      refine Decomposed.single
        [.eqs true ((A.filter fun p => decide (p.1 ≠ p.2)).map (atomEq tbl)),
          .eqs false (((repsOf A).filter fun a => !tbl.any fun e => decide (e.1 = a)).flatMap
            fun a => ((repsOf A).filter fun b => decide (a.val < b.val)).map
              fun b => (.metaVar a, nameOf tbl b))] ?_ ?_ _ List.mem_cons_self
      · simp [Piece.denote, Function.comp_def, List.map_flatMap, Constraint.eqTerm]
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl)
        · refine .atoms hp fun e he x hx => ?_
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          unfold atomEq at hx
          split at hx <;> rcases hx with rfl | rfl <;> exact hnm _
        · refine .atoms hp fun e he x hx => ?_
          obtain ⟨a, -, he⟩ := List.mem_flatMap.mp he
          obtain ⟨b, -, rfl⟩ := List.mem_map.mp he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact .inl ⟨a, rfl⟩
          · exact hnm b
    · obtain ⟨Es, hEs, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.any_eq_true, decide_eq_true_eq] at hmem
      obtain ⟨_, hp, rfl⟩ := hmem
      intro c hc
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hc
      refine Decomposed.single [.eqs true E] ?_ ?_ _ List.mem_cons_self
      · simp [Piece.denote, Constraint.eqTerm]
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p rfl
        exact EqsFrom.union hp hEs hE
  · cases h

/-- **The equations of two atoms identified are pairs of patterns**: the atoms' own equation,
or those of their arguments where both are applications of one symbol (`atomEquations`). -/
theorem atomEquations_pairs (T : GTheory Sig) (u v : Sig.GTermPattern) :
    ∃ E : List (Sig.GTermPattern × Sig.GTermPattern),
      atomEquations T u v = E.map (fun e => Constraint.eqTerm e.1 e.2) ∧
      (E = [(u, v)] ∨ ∃ f as bs, u = .func f as ∧ v = .func f bs ∧ E = as.zip bs) := by
  unfold atomEquations
  split
  · rename_i f as g bs
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨-, rfl⟩, -⟩ := hc
      exact ⟨as.zip bs, rfl, .inr ⟨f, as, bs, rfl, rfl, rfl⟩⟩
    · exact ⟨[(_, _)], rfl, .inl rfl⟩
  · exact ⟨[(u, v)], rfl, .inl rfl⟩

/-- **`splitGroupAtoms`**: two atoms of an equation in a group, identified or apart.  The equal
case puts their equation in front, or the equations of their arguments where both are
applications of one symbol the carrier normalizes argument-wise (`atomEquations`); the apart case
their negated equation.  Both are equations whose pairs come from the context's equation and its
group (`EqsFrom.groupAtoms`). -/
theorem splitGroupAtoms_decomposition {l r u v : Sig.GTermPattern}
    (h : checkSplitGroupAtomsReduction registry next ctx l r u v = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkSplitGroupAtomsReduction at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, List.any_eq_true] at hc
    obtain ⟨⟨-, d, hd, hde⟩, hat⟩ := hc
    have hin : Constraint.eqTerm l r ∈ ctx ∨ Constraint.eqTerm r l ∈ ctx := by
      simp only [isEquationOf, Bool.or_eq_true, beq_iff_eq] at hde
      rcases hde with rfl | rfl
      · exact .inl hd
      · exact .inr hd
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · obtain ⟨E, hE, hshape⟩ := atomEquations_pairs registry.theory u v
      rw [hE]
      exact Decomposed.one (.eqs true E) rfl (.groupAtoms hin hat hshape) _ List.mem_cons_self
    · exact Decomposed.one (.eqs false [(u, v)]) rfl (.groupAtoms hin hat (.inl rfl)) _
        List.mem_cons_self
  · cases h

/-- **`changeVar`**: a change of variables in a group puts the definition of `?x` by the new
`?k` times its term in front (`EqsFrom.changeVar`). -/
theorem changeVar_decomposition {x : TermMetaId} {f : Sig.FunSym} {s : Sig.GTermPattern}
    (hr : (Reduction.changeVar x f s).dataPasses ShapeTest.scope = true)
    (h : checkChangeVarReduction registry next ctx x f s = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkChangeVarReduction at h
  dsimp only at h
  split at h
  · cases h
    exact Decomposed.one (.eqs true [(.metaVar x, .func f [.metaVar ⟨next.term⟩, s])]) rfl
      (.changeVar hr)
  · cases h

/-- The instance of a universal adds its residual, in normal form. -/
theorem instantiate_decomposition {φ : NNFFormula Sig} {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (hr : (Reduction.instantiate φ σ ρ).dataPasses ShapeTest.scope = true)
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkInstantiateReduction at h
  split at h
  · rename_i hφ
    dsimp only at h
    split at h
    · cases h
      exact fun _ hc => absurd hc List.not_mem_nil
    · rename_i ψ _ hψ
      cases h
      have h1 := Decomposed.one (registry := registry) (sources := sources) (next := next)
        (ctx := ctx) (.inst φ σ ρ ψ) rfl ⟨List.contains_iff_mem.mp hφ, hψ, hr⟩
      exact h1
    · cases h
  · cases h

theorem openExistsMsg_decomposition {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg registry.theory next ctx φ = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkOpenExistsMsg at h
  split at h
  · rename_i hφ
    split at h
    · rename_i s x body
      dsimp only at h
      split at h
      · rename_i hcf
        cases h
        have hφ := List.contains_iff_mem.mp hφ
        refine .single [.openMsg s x body ⟨next.term⟩, .solved (.exM s x body)]
          (by simp [Piece.denote]) fun p hp => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨hφ, rfl, hcf⟩
        · exact ⟨hφ, by simp [NNFFormula.nesting], solvedBy_openMsg hcf
            (List.mem_append_left _ List.mem_cons_self) fun d hd =>
              List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ hd))⟩
      · cases h
    · cases h
  · cases h

theorem openExistsAction_decomposition {φ : NNFFormula Sig}
    (h : checkOpenExistsAction registry.theory next ctx φ = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkOpenExistsAction at h
  split at h
  · rename_i hφ
    split at h
    · rename_i bound A slot
      split at h
      · rename_i hs
        subst hs
        cases h
        have hφ := List.contains_iff_mem.mp hφ
        refine .single [.openAtom slot (.atom true (.action A slot)) ⟨next.slot⟩ true
          (.action A slot), .solved (.exT slot (.atom true (.action A slot)))]
          (by simp [Piece.denote, FormulaAtom.renameSlot, Constraint.observed]) fun p hp => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨hφ, rfl, List.mem_cons_self⟩
        · refine ⟨hφ, by simp [NNFFormula.nesting], solvedBy_openAtoms (p := ⟨next.slot⟩)
            (atoms := [(true, .action A slot)]) rfl fun sa hsa => ?_⟩
          rw [List.mem_singleton.mp hsa]
          exact List.mem_append_left _ (by
            simp [FormulaAtom.renameSlot, Constraint.observed])
      · cases h
    · cases h
  · cases h

theorem decomposeFormula_decomposition {φ : NNFFormula Sig}
    (h : checkDecomposeFormula registry.theory next ctx φ = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkDecomposeFormula at h
  split at h
  · rename_i hφ
    have hφ' := List.contains_iff_mem.mp hφ
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
    · rename_i _ a b
      exact .single [.part _ a, .part _ b] rfl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl)
        · exact ⟨hφ', .andL⟩
        · exact ⟨hφ', .andR⟩)
    · rename_i _ a b
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Decomposed.one (.part _ a) rfl ⟨hφ', .orL⟩ _
          List.mem_cons_self
      · exact Decomposed.one (.part _ b) rfl ⟨hφ', .orR⟩ _
          List.mem_cons_self
  · cases h

theorem rewriteObserved_decomposition {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction registry.theory next ctx A src dst = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkRewriteObservedReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    split at h
    · rename_i heq
      cases h
      obtain ⟨c₀, hc₀, hc₀s⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? hslot)
      have hobs : Constraint.observed A slot ∈ ctx.expand := by
        split at hc₀s
        · split at hc₀s
          · cases hc₀s
            rename_i hA
            subst hA
            exact hc₀
          · cases hc₀s
        · cases hc₀s
      refine .single [.rewritten A src dst slot] rfl ?_
      simp only [List.mem_singleton, forall_eq]
      refine ⟨hobs, ?_⟩
      simpa only [Bool.or_eq_true, List.contains_iff_mem] using heq
    · cases h

theorem decomposeTermEq_decomposition {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkDecomposeTermEqReduction at h
  split at h
  · rename_i f as g bs
    split at h
    · rename_i hgate
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hgate
      split at h
      · rename_i hfg
        obtain ⟨rfl, -⟩ := hfg
        cases h
        exact .one (.eqs true (as.zip bs)) rfl (EqsFrom.args hgate.2 (.inl ⟨rfl, rfl⟩))
      · cases h
    · cases h
  · unfold decomposeResolved at h
    split at h
    · rename_i hin₀
      have hin : Constraint.eqTerm l r ∈ ctx ∨ Constraint.eqTerm r l ∈ ctx := by
        simpa only [Bool.or_eq_true, List.contains_iff_mem] using hin₀
      have hres := EqsFrom.resolved (registry := registry) hin
      unfold afterDefs at hres
      dsimp only at h
      generalize hl : resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) l = L at h hres
      generalize hr : resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) r = R at h hres
      split at h
      · rename_i f as g bs
        split at h
        · rename_i hgate
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
          obtain ⟨-, rfl, -⟩ := hgate
          cases h
          exact .one (.eqs true (as.zip bs)) rfl (EqsFrom.args hin (.inr ⟨hl, hr⟩))
        · cases h
      · cases h
        refine .one (.eqs true _) ?_ hres
        rfl
      · cases h
        refine .one (.eqs true _) ?_ hres
        rfl
      · cases h
    · cases h

theorem openExistsFormula_decomposition {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula registry.theory next ctx φ = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkOpenExistsFormula at h
  split at h
  · rename_i hφ₀
    have hφ := List.contains_iff_mem.mp hφ₀
    split at h
    · rename_i bound body
      split at h
      · rename_i atoms hatoms
        cases h
        refine .single ((atoms.map fun sa => .openAtom bound body ⟨next.slot⟩ sa.1 sa.2) ++
            [.solved (.exT bound body)])
          (by rw [List.flatMap_append, flatMap_map_denote _ _ _ fun _ => rfl]; rfl) ?_
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp hp
          exact ⟨hφ, rfl, by simpa [hatoms] using hsa⟩
        · rw [List.mem_singleton.mp hp]
          exact ⟨hφ, by simp [NNFFormula.nesting], solvedBy_openAtoms hatoms fun sa hsa =>
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hsa))⟩
      · unfold openExistsGeneral at h
        dsimp only at h
        split at h
        · rename_i hcf
          cases h
          refine .single [.openSlot bound body ⟨next.slot⟩, .solved (.exT bound body)]
            (by simp [Piece.denote]) fun p hp => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact ⟨hφ, rfl, hcf⟩
          · exact ⟨hφ, by simp [NNFFormula.nesting],
              solvedBy_openSlot hcf (List.mem_append_left _ List.mem_cons_self)⟩
        · cases h
    · cases h
  · cases h

theorem chainUnique_decomposition {A : GActionPattern Sig} {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals cases h
  exact .one (.same _ _) rfl trivial

theorem nodeEq_decomposition {s t : TimeMetaId}
    (h : checkNodeEqReduction registry.theory next ctx s t = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkNodeEqReduction at h
  split at h
  · split at h
    · cases h
    · cases h
      unfold nodeEqBranches
      split
      · exact .one (.eqs true _) rfl .params
      · exact fun _ hc => absurd hc List.not_mem_nil
  · cases h

theorem edgeUnique_decomposition {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction registry.theory next ctx e₁ e₂ = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals cases h
  all_goals first
    | exact fun _ hc => absurd hc List.not_mem_nil
    | exact .one (.same _ _) rfl trivial

theorem splitNotBefore_decomposition {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction registry.theory next ctx i j = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkSplitNotBeforeReduction at h
  repeat' split at h
  all_goals cases h
  all_goals intro c hc
  -- the case list `[]` is closed by `simp`: it has no member
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  · rw [hc]
    exact Decomposed.one (.same i j) rfl trivial _ List.mem_cons_self
  · rw [hc]
    exact Decomposed.one (.before j i) rfl trivial _ List.mem_cons_self
  · rcases hc with rfl | rfl
    · exact Decomposed.one (.same i j) rfl trivial _ List.mem_cons_self
    · exact Decomposed.one (.before j i) rfl trivial _ List.mem_cons_self

theorem injectiveEdge_decomposition {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat} {j : TimeMetaId}
    (h : checkInjectiveEdgeReduction registry next ctx s k t l j = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkInjectiveEdgeReduction at h
  split at h
  · cases h
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with ((hc | rfl) | hc) | rfl
    · split at hc
      · simp at hc
      · rw [List.mem_singleton.mp hc]
        exact Decomposed.one (.same j s) rfl trivial _ List.mem_cons_self
    · exact Decomposed.one (.before j s) rfl trivial _ List.mem_cons_self
    · split at hc
      · simp at hc
      · rw [List.mem_singleton.mp hc]
        exact Decomposed.one (.same j t) rfl trivial _ List.mem_cons_self
    · exact Decomposed.one (.before t j) rfl trivial _ List.mem_cons_self
  · cases h

theorem injectiveMono_decomposition {i : TimeMetaId} {l : Nat} {j : TimeMetaId} {l' p : Nat}
    (h : checkInjectiveMonoReduction registry next ctx i l j l' p = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkInjectiveMonoReduction at h
  split at h
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, hn, m, hm, f, u, as, bs, s, t, hP, hQ, hs, ht, hcase⟩ := injectiveMonoCase_spec hc
    intro x hx
    rw [List.mem_singleton.mp hx]
    rcases hcase with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, -, -, rfl⟩
    · exact Decomposed.one (.eqs true [(s, t)]) rfl
        (EqsFrom.premiseArgs hn hP hm hQ (by simpa [GFact.argAt] using hs)
          (by simpa [GFact.argAt] using ht)) _ List.mem_cons_self
    · exact Decomposed.one (.same i j) rfl trivial _ List.mem_cons_self
    · exact Decomposed.one (.before i j) rfl trivial _ List.mem_cons_self
  · cases h

theorem irreducibleEq_decomposition {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkIrreducibleEqReduction at h
  split at h
  · rename_i hpq
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hpq
    split at h
    · rename_i f as g bs
      dsimp only at h
      split at h
      · rename_i hfg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfg
        obtain ⟨⟨⟨rfl, -⟩, -⟩, -⟩ := hfg
        cases h
        exact .one (.eqs true (as.zip bs)) rfl (EqsFrom.irreducible hpq.1.2 hpq.2)
      · cases h
    · cases h
  · cases h

/-- **`solveAction` at a slot with a node**: one case per action of the node that can be the
goal's, the equations of their arguments. -/
theorem nodeActionBranches_decomposition {s : TimeMetaId} {A : GActionPattern Sig} {n : Node Sig}
    (hn : (nodesAt ctx s).head? = some n) (hA : Constraint.observed A s ∈ ctx.expand) :
    ∀ c ∈ nodeActionBranches registry next ctx n A, Decomposed registry sources next ctx c := by
  intro c hc
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, ha, hac⟩ := hc
  split at hac
  · cases hac
  · obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp hac
    exact Decomposed.one (.eqs true (E.filter fun e => e.1 != e.2)) rfl
      (EqsFrom.actions hn ha hA hE) _ List.mem_cons_self

/-- **`solveAction` at a slot without a node**: one case per rule and action of it that can be
the goal's, the step of the rule there for it. -/
theorem actionOriginBranches_decomposition {s : TimeMetaId} {A : GActionPattern Sig}
    (hn : (nodesAt ctx s).head? = none) (hA : Constraint.observed A s ∈ ctx.expand) :
    ∀ c ∈ actionOriginBranches registry next ctx A s, Decomposed registry sources next ctx c := by
  intro c hc
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ap, hap, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact Decomposed.one (.step lr u (max (metaCeil A.metas) next.term) s next.slot) rfl
      ⟨hlr, StepGoal.action hA hn hap hu rfl rfl,
        fun h => absurd (h ▸ hap : ap ∈ ([] : List (GActionPattern Sig))) List.not_mem_nil,
        fun hkd => Bool.eq_false_iff.mpr fun hc => by
          have := (kd_rule_of_kdFromOutputs hkd hlr hc).1
          rw [this] at hap
          cases hap⟩
      _ List.mem_cons_self

theorem solveAction_decomposition {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkSolveActionReduction at h
  split at h
  · rename_i hA
    have hA := List.contains_iff_mem.mp hA
    split at h
    · rename_i n hn
      cases h
      exact nodeActionBranches_decomposition registry hn hA
    · rename_i hn
      cases h
      exact actionOriginBranches_decomposition registry hn hA
  · cases h

/-- **`solvePremise` by the rules**: one case per rule and conclusion of it that can be the
premise, the step of the rule at a new slot and the edge from that conclusion to the premise. -/
theorem solvePremiseBranches_decomposition {t : TimeMetaId} {l : Nat} {n : Node Sig}
    {P : GFactPattern Sig} (hn : (nodesAt ctx t).head? = some n)
    (hP : n.premiseN? registry.theory l = some P)
    (hkdP : (‹RegistryEvidence registry›.kdFromOutputs &&
      (DeconstructionFirst.kdArg? P).isSome) = false) :
    ∀ c ∈ solvePremiseBranches registry next ctx P t l, Decomposed registry sources next ctx c := by
  intro c hc
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ⟨fp, k⟩, hk₀, hc⟩ := hc
  have hk := List.mk_mem_zipIdx_iff_getElem?.mp hk₀
  dsimp only at hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    refine Decomposed.single [.edge ⟨next.slot⟩ k t l,
      .step lr u (max (metaCeil P.metas) next.term) ⟨next.slot⟩ (next.slot + 1)]
      (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl) ?_ _
      List.mem_cons_self
    have hbody := subset_withExploit registry
      (unifiedRuleBody lr u (max (metaCeil P.metas) next.term) ⟨next.slot⟩) (next.slot + 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl)
    · refine EdgeFrom.provides (off := max (metaCeil P.metas) next.term) hn hP hk hu ?_ ?_
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (hbody List.mem_cons_self))
      · intro e he
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (hbody (List.mem_append_right _ he)))
    · refine ⟨hlr, .premise hn hP hk hu rfl rfl rfl, fun _ => ⟨k, t, l, List.mem_cons_self⟩,
        fun hkd => Bool.eq_false_iff.mpr fun hc => ?_⟩
      -- the rule concludes one `KD`, so the premise is a `KD`, which the chain solves instead
      obtain ⟨-, ρ, hρ⟩ := kd_rule_of_kdFromOutputs hkd hlr hc
      rw [hρ] at hk
      obtain ⟨rfl, rfl⟩ : k = 0 ∧ fp = .KD ρ := by
        match k, hk with
        | 0, h => exact ⟨rfl, (Option.some.inj h).symm⟩
        | _ + 1, h => simp at h
      cases P <;> simp [unifyFact] at hu
      simp [hkd, DeconstructionFirst.kdArg?] at hkdP

theorem solvePremise_decomposition {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkSolvePremiseReduction at h
  split at h
  · rename_i n hn
    split at h
    · rename_i P hP
      split at h
      · rename_i hkd
        cases h
        obtain ⟨w, rfl⟩ : ∃ w, P = .KD w := by
          cases P <;> simp [DeconstructionFirst.kdArg?] at hkd ⊢
        unfold kdPremiseBranch
        refine .single [.recorded (AttackerRules.irecv Sig) ([], []) next.term ⟨next.slot⟩
          (next.slot + 1), .chain ⟨next.slot⟩ t l] ?_ ?_
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            denote_recorded_irecv]
          rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro p (rfl | rfl)
          · exact ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, t, l, by simp⟩
          · exact ⟨⟨_, _, List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self),
              .inl rfl⟩, n, w, hn, hP⟩
      · rename_i hkd
        cases h
        exact solvePremiseBranches_decomposition registry hn hP (Bool.eq_false_iff.mpr hkd)
    · cases h
  · cases h

/-- **`chainStep`**: the chain ends, an edge and the equations between the parts of its two
`KD`s; or it goes into the `KD` premise of a step of a deconstruction rule, the edge into it, the
step recorded and exploited, its unification's equations and the chain on from it. -/
theorem chainStep_decomposition {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkChainStepAtReduction at h
  split at h
  · rename_i hch₀
    have hch := List.contains_iff_mem.mp hch₀
    split at h
    · rename_i a w ha hw
      cases h
      obtain ⟨m, hm, hmw⟩ := Option.bind_eq_some_iff.mp hw
      unfold chainStepAtBranches
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · split at hc
        · rename_i E hE
          refine Decomposed.single [.edge s k t l, .eqs true E]
            (by simp [Piece.denote, Constraint.eqTerm]) ?_ _ hc
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro p (rfl | rfl)
          · refine EdgeFrom.ends hch ha hw hE fun e he => ?_
            exact List.mem_append_left _ (List.mem_cons_of_mem _ he)
          · exact EqsFrom.ends hch ha hw hE
        · cases hc
      · obtain ⟨lr, hlr, hc⟩ := List.mem_flatMap.mp hc
        split at hc
        · rename_i hdec
          obtain ⟨⟨P, kd⟩, hPkd₀, hP⟩ := List.mem_filterMap.mp hc
          have hPkd := List.mk_mem_zipIdx_iff_getElem?.mp hPkd₀
          dsimp only at hP
          split at hP
          · rename_i carrier
            split at hP
            · cases hP
            · obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp hP
              refine Decomposed.single [.edge s k ⟨next.slot⟩ kd,
                .recorded lr found next.term ⟨next.slot⟩ (next.slot + 1), .chain ⟨next.slot⟩ t l]
                (by simp [Piece.denote]) ?_ _ List.mem_cons_self
              have hnode := node_mem_withExploit_stepRecord registry lr
                (found.1.toSubstOffset next.term) ⟨next.slot⟩ (next.slot + 1)
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro p (rfl | rfl | rfl)
              · refine EdgeFrom.unfolds (off := next.term) hch ha hPkd (.inl hfound) ?_ ?_
                · exact List.mem_append_left _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ (List.mem_append_left _ hnode)))
                · intro e he
                  exact List.mem_append_left _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ (List.mem_append_right _ he)))
              · exact ⟨rfl, rfl, rfl, .inr ⟨hlr, hdec, s, k, t, l, a, kd, carrier, hch, ha,
                  hPkd, .inl hfound⟩, t, l, by simp⟩
              · exact ⟨⟨lr, _, List.mem_append_left _ (List.mem_cons_of_mem _
                  (List.mem_append_left _ (List.mem_append_left _ hnode))), .inr hdec⟩,
                  m, w, hm, hmw⟩
          · cases hP
        · cases hc
    · cases h
  · cases h

/-- **`chainStep` over non-redundant traces**: as `chainStep_decomposition`; at the union
deconstruction of a union symbol of `unions`, the step's unification takes an element out of the
chain's start (`ChainUnifies`). -/
theorem chainStepR_decomposition {unions : List Sig.FunSym} {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat}
    (h : checkChainStepR registry unions next ctx s k t l = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkChainStepR at h
  split at h
  · rename_i hch₀
    have hch := List.contains_iff_mem.mp hch₀
    split at h
    · rename_i a w ha hw
      cases h
      obtain ⟨m, hm, hmw⟩ := Option.bind_eq_some_iff.mp hw
      intro c hc
      rcases mem_chainStepAtBranchesR hc with ⟨E, hE, rfl⟩ |
          ⟨lr, hlr, kd, carrier, found, hdec, hPkd, -, hfound, rfl⟩
      · refine Decomposed.single [.edge s k t l, .eqs true E]
          (by simp [Piece.denote, Constraint.eqTerm]) ?_ _ (List.mem_singleton_self _)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl)
        · refine EdgeFrom.ends hch ha hw hE fun e he => ?_
          exact List.mem_append_left _ (List.mem_cons_of_mem _ he)
        · exact EqsFrom.ends hch ha hw hE
      · have hfound' : ChainUnifies registry ctx next.term lr carrier
            (afterDefs registry.theory ctx a) found := by
          rcases hfound with hf | ⟨un, -, hc, hm⟩
          · exact .inl hf
          · exact .inr ⟨un, hc, hm⟩
        unfold chainLinkCase
        refine Decomposed.single [.edge s k ⟨next.slot⟩ kd,
          .recorded lr found next.term ⟨next.slot⟩ (next.slot + 1), .chain ⟨next.slot⟩ t l]
          (by simp [Piece.denote]) ?_ _ (List.mem_singleton_self _)
        have hnode := node_mem_withExploit_stepRecord registry lr
          (found.1.toSubstOffset next.term) ⟨next.slot⟩ (next.slot + 1)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl)
        · refine EdgeFrom.unfolds (off := next.term) hch ha hPkd hfound' ?_ ?_
          · exact List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_left _ hnode)))
          · intro e he
            exact List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_right _ he)))
        · exact ⟨rfl, rfl, rfl, .inr ⟨hlr, hdec, s, k, t, l, a, kd, carrier, hch, ha,
            hPkd, hfound'⟩, t, l, by simp⟩
        · exact ⟨⟨lr, _, List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_append_left _ hnode))), .inr hdec⟩,
            m, w, hm, hmw⟩
    · cases h
  · cases h

theorem kuImplicit_decomposition {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkKuImplicitReduction at h
  split at h
  · rename_i f as
    split at h
    · rename_i hlog
      cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hlog
      exact .single _ (kuImplicitAdded_eq registry next.slot j 0 as).symm
        (fits_logged (Nat.le_refl _) hlog.2 fun a ha => .inl ⟨f, as, rfl, ha⟩)
    · cases h
  · cases h

theorem kuUnion_decomposition {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkKuUnionReduction at h
  split at h
  · rename_i u a b
    split at h
    · rename_i hlog
      cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hlog
      exact .single _ (kuImplicitAdded_eq registry next.slot j 0 _).symm
        (fits_logged (Nat.le_refl _) hlog.2 fun _ ha => .inr (.inl ⟨u, (List.mem_filter.mp ha).1⟩))
    · cases h
  · cases h

omit [RegistryEvidence registry] in
/-- An atom the split reads off a pattern is an atom of it. -/
theorem mem_atomsP_of_splitPatternAtoms {G : SymbolGroup Sig.toGTermSignature}
    {t u : Sig.GTermPattern} (h : u ∈ splitPatternAtoms registry G ctx t) : u ∈ G.atomsP t := by
  unfold splitPatternAtoms at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · exact List.mem_eraseDups.mp (List.mem_filter.mp h).1
  · cases h

theorem kuGroup_decomposition {groups : List (SymbolGroup Sig.toGTermSignature)}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuGroupReduction registry groups next ctx t j = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkKuGroupReduction at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i G _
  split at h
  · rename_i hlog
    generalize hA : splitPatternAtoms registry G ctx t = atoms at h
    cases atoms with
    | nil => cases h
    | cons a as =>
      cases h
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hlog
      exact .single _ (kuImplicitAdded_eq registry next.slot j 0 _).symm
        (fits_logged (Nat.le_refl _) hlog fun x hx => .inr (.inr ⟨G,
          mem_atomsP_of_splitPatternAtoms registry (by rw [hA]; exact hx)⟩))
  · cases h

theorem kuUnique_decomposition {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact .one (.same i j) rfl trivial
  · cases h

theorem kdUnique_decomposition {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact .one (.same i j) rfl trivial
  · cases h

theorem kdBeforeKu_decomposition {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  have after : kdBeforeKuAfter registry heads next ctx t i j = some cases →
      ∀ c ∈ cases, Decomposed registry sources next ctx c := by
    intro h
    unfold kdBeforeKuAfter at h
    dsimp only at h
    split at h
    · rename_i hlog
      have hlog : KULoggedAt registry ctx t j := .inr hlog
      split at h
      · cases h
        exact .single (.before i j :: coercePieces registry heads t j)
          (by rw [List.flatMap_cons, flatMap_coercePieces]; rfl)
          fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · trivial
            · exact fits_coercePieces hlog p hp
      · split at h
        · cases h
          exact .single (coercePieces registry heads t j) (flatMap_coercePieces heads t j)
            (fits_coercePieces hlog)
        · cases h
    · cases h
  unfold checkKdBeforeKuReduction at h
  split at h
  · split at h
    · rename_i hlog
      have hlog : KULoggedAt registry ctx t j := .inl (List.contains_iff_mem.mp hlog)
      split at h
      · cases h
        exact .single (.before i j :: coercePieces registry heads t j)
          (by rw [List.flatMap_cons, flatMap_coercePieces]; rfl)
          fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · trivial
            · exact fits_coercePieces hlog p hp
      · split at h
        · cases h
          exact .single (coercePieces registry heads t j) (flatMap_coercePieces heads t j)
            (fits_coercePieces hlog)
        · exact after h
    · exact after h
  · cases h

/-- **A case of a list of graph sources at an action** is the case of a source at its use
(`GraphSource.caseAt`). -/
theorem graphActionCases?_decomposition {sources : List (GraphSource Sig)} {s : TimeMetaId}
    {A : GActionPattern Sig} (h : graphActionCases? registry sources next ctx s A = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold graphActionCases? at h
  split at h
  · cases h
  split at h
  · obtain ⟨g, hg, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, hu, hcu⟩ := Option.bind_eq_some_iff.mp hcs
    rw [GraphSource.casesAt?_eq] at hcu
    split at hcu
    · rename_i cs hcases
      split at hcu
      · rename_i happ
        cases hcu
        intro c hc
        obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
        -- the case's context is the piece's in front of the context; its supply is the source's
        obtain ⟨ps, hc', hfit⟩ := Decomposed.one (.imported g next u leaf) rfl
          ⟨rfl, hg, cs, hcases, hleaf, happ, A, s, hu⟩ _ List.mem_cons_self
        exact ⟨ps, hc', hfit⟩
      · cases hcu
    · cases hcu
  · cases h

omit [RegistryEvidence registry] in
/-- **`substitute`**: the context with a definition substituted, with the definition in front
where the context has it only below symbols, as the checker writes them (`Rewritten`). -/
theorem substitute_decomposition {x : TermMetaId} {t : Sig.GTermPattern} {pos : Nat}
    (h : checkSubstituteReduction registry next ctx x t pos = some cases) :
    ∀ c ∈ cases, Rewritten registry ctx c.2 := by
  have hx : x ∉ t.metas := by
    intro hm
    unfold checkSubstituteReduction at h
    simp only [List.contains_iff_mem.mpr hm, ↓reduceIte] at h
    cases h
  rcases checkSubstituteReduction_cases h with ⟨rfl, hin⟩ | ⟨rfl, hin⟩
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact .substitute (X := []) ⟨hx, .inl ⟨hin, rfl⟩⟩
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact .substitute ⟨hx, .inr ⟨hin, rfl⟩⟩

omit [RegistryEvidence registry] in
/-- **`substituteSlot`**: the context with a slot it equates with another renamed, as the checker
writes it, less the equation of the two where nothing else names the renamed slot
(`Rewritten.renameSlot`). -/
theorem substituteSlot_rewritten {s t : TimeMetaId}
    (h : checkSubstituteSlotReduction next ctx s t = some cases) :
    ∀ c ∈ cases, Rewritten registry ctx c.2 := by
  obtain ⟨he, rfl⟩ := checkSubstituteSlotReduction_cases h
  intro c hc
  rw [List.mem_singleton.mp hc]
  exact .renameSlot he

/-- **`variants`**: each case of a variant is the variant's equations (`variantEqs`), its
normal-form conditions, and the equation of its result with the other side, in front of the
context. -/
theorem variants_decomposition {l r : Sig.GTermPattern}
    (hr : (Reduction.variants l r).dataPasses ShapeTest.scope = true)
    (h : checkVariantsReduction registry next ctx l r = some cases) :
    ∀ c ∈ cases, Decomposed registry sources next ctx c := by
  unfold checkVariantsReduction at h
  split_ifs at h with hmem
  dsimp only at h
  split at h
  case h_2 => simp at h
  rename_i f args hl
  split at h
  case h_2 => simp at h
  rename_i V hV
  simp only [Option.some.injEq] at h
  subst h
  have hside : l = r ∨ (l, r) ∈ ctxEqPairs registry.theory ctx ∨
      (r, l) ∈ ctxEqPairs registry.theory ctx := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hmem
    rcases hmem with h | ⟨e, he, h | h⟩
    · exact .inl h
    · exact .inr (.inl (h ▸ he))
    · exact .inr (.inr (h ▸ he))
  have hsplit : VariantSplit registry ctx l r f args V := ⟨hside, hr, hl, hV⟩
  intro c hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hvV := (List.mem_filter.mp hv).1
  generalize max next.term (metaCeil (args.flatMap (·.metas) ++ r.metas)) = k
  refine ⟨[Piece.eqs true (variantEqs registry.theory k args v)] ++
      v.normal.map (fun p => Piece.normal
        (.irreducible (p.subst (variantSubst registry.theory k v.args args)))) ++
      (if v.result.subst (variantSubst registry.theory k v.args args) = .func f args then []
        else [Piece.eqs true
          [(v.result.subst (variantSubst registry.theory k v.args args), r)]]), ?_, ?_⟩
  · simp only [variantBranch]
    congr 1
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Piece.denote, variantEqs, List.map_append, List.map_map, List.flatMap_map]
    split <;> simp [Constraint.eqTerm, Function.comp_def, ← List.map_eq_flatMap]
  · intro p hp
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hp
    rcases hp with (rfl | ⟨q, hq, rfl⟩) | hp
    · exact EqsFrom.variant hsplit hvV
    · exact NormalFrom.variant hsplit hvV hq
    · split at hp
      · cases hp
      · rw [List.mem_singleton.mp hp]
        exact EqsFrom.variantResult hsplit hvV

omit [RegistryEvidence registry] in
/-- **`constructionNormal`**: the one case is the normal-form condition of the construction node
in front of the context (`Marked`), which the checker marks only over a carrier with a table of
variants or a group. -/
theorem constructionNormal_marked {syms symsAC : List Sig.FunSym} {s : TimeMetaId}
    (h : checkConstructionNormalReduction registry syms symsAC next ctx s = some cases) :
    ∀ c ∈ cases, Marked registry next ctx c := by
  unfold checkConstructionNormalReduction at h
  split at h
  · cases h
  · rename_i hg
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c' hc'
    rw [List.mem_singleton.mp hc']
    exact ⟨syms, symsAC, s, c, by simpa using hg, hc, rfl⟩

end Checkers

end Tamalean.Metatheory.Refutation.Search
