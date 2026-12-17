module

public import Tamalean.Metatheory.Search.EquationMoves
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
import Tamalean.Engine.Proof.Matching.MatchSound

/-!
# Matching a pattern against the encoding of another

The check reads a normal-form condition at values that encode the context's open variables as
fresh names above every name it mentions (`normalValues`), and the closer of irreducible
applications reads the same condition as patterns, after the context's definitions
(`irreducibleClash`, `rewritingVariant`).  The lemmas here go from one reading to the other:

* the encoding of metavariables as fresh names above a pattern's own is injective
  (`encodeMetas_inj`);
* a pattern without fresh names whose instance is the encoding of a pattern matches that pattern
  (`matchTermPat_of_encode`, `matchTermPatList_of_encode`);
* an irreducible application whose resolved arguments a rewriting case of its symbol's table
  matches closes the leaf (`leafCloses_of_rewritingVariant`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Encodings of patterns -/

/-- **The encoding of metavariables as fresh names above a pattern's own is injective.** -/
theorem encodeMetas_inj {off : Nat} :
    ∀ (a b : Sig.GTermPattern), a.freshCeil ≤ off → b.freshCeil ≤ off →
      a.encodeMetas off = b.encodeMetas off → a = b := by
  intro a
  induction a using GTermPattern.inductionOn with
  | metaVar m =>
      intro b _ hb h
      cases b with
      | metaVar m' =>
          simp only [GTermPattern.encodeMetas, GTerm.fresh.injEq, Nat.add_left_cancel_iff] at h
          cases m; cases m'
          simp_all
      | fresh n =>
          simp only [GTermPattern.encodeMetas, GTerm.fresh.injEq] at h
          simp only [GTerm.freshCeil] at hb
          omega
      | const _ | func _ _ => simp [GTermPattern.encodeMetas] at h
  | fresh n =>
      intro b ha _ h
      cases b with
      | metaVar m' =>
          simp only [GTermPattern.encodeMetas, GTerm.fresh.injEq] at h
          simp only [GTerm.freshCeil] at ha
          omega
      | fresh n' => simpa [GTermPattern.encodeMetas] using h
      | const _ | func _ _ => simp [GTermPattern.encodeMetas] at h
  | const c =>
      intro b _ _ h
      cases b <;> simp_all [GTermPattern.encodeMetas]
  | func f as ih =>
      intro b ha hb h
      cases b with
      | func g bs =>
          simp only [GTermPattern.encodeMetas_func, GTerm.func.injEq] at h
          obtain ⟨rfl, hmap⟩ := h
          congr 1
          have key : ∀ (xs ys : List Sig.GTermPattern), (∀ x ∈ xs, x ∈ as) →
              (∀ x ∈ xs, x.freshCeil ≤ off) → (∀ y ∈ ys, y.freshCeil ≤ off) →
              xs.map (·.encodeMetas off) = ys.map (·.encodeMetas off) → xs = ys := by
            intro xs
            induction xs with
            | nil => intro ys _ _ _ h; cases ys <;> simp_all
            | cons x xs ihx =>
                intro ys hxs hx hy h
                cases ys with
                | nil => simp at h
                | cons y ys =>
                    simp only [List.map_cons, List.cons.injEq] at h
                    rw [ih x (hxs x List.mem_cons_self) y (hx x List.mem_cons_self)
                      (hy y List.mem_cons_self) h.1,
                      ihx ys (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
                        (fun z hz => hx z (List.mem_cons_of_mem _ hz))
                        (fun z hz => hy z (List.mem_cons_of_mem _ hz)) h.2]
          exact key as bs (fun _ h => h)
            (fun x hx => Nat.le_trans (GTermPattern.freshCeil_le_of_mem hx) ha)
            (fun y hy => Nat.le_trans (GTermPattern.freshCeil_le_of_mem hy) hb) hmap
      | _ => simp [GTermPattern.encodeMetas] at h

/-- The bindings agree with the valuation `θ` through the encoding. -/
def BindsEncoded (off : Nat) (θ : Sig.TermValuation) (σ : Bindings Sig) : Prop :=
  ∀ x b, σ.lookup x = some b → b.encodeMetas off = θ x ∧ b.freshCeil ≤ off

/-- **A pattern without fresh names matches a pattern whose encoding is one of its instances**:
`G` under `θ` is `a` with its metavariables as fresh names above its own, so the matcher, which
binds `G`'s metavariables to parts of `a`, succeeds from bindings that agree with `θ`. -/
theorem matchTermPat_of_encode {off : Nat} {θ : Sig.TermValuation} :
    ∀ (G a : Sig.GTermPattern) (σ : Bindings Sig), G.freshFree = true → a.freshCeil ≤ off →
      BindsEncoded off θ σ → G.eval θ = a.encodeMetas off →
      ∃ σ', matchTermPat G a σ = some σ' ∧ BindsEncoded off θ σ' := by
  intro G
  induction G using GTermPattern.inductionOn with
  | metaVar x =>
      intro a σ _ ha hσ h
      simp only [GTermPattern.eval_metaVar] at h
      cases hl : σ.lookup x with
      | some b =>
          have hb := hσ x b hl
          have hba : b = a := encodeMetas_inj b a hb.2 ha (hb.1.trans h)
          subst hba
          exact ⟨σ, by simp [matchTermPat, Bindings.bind, hl], hσ⟩
      | none =>
          refine ⟨(x, a) :: σ, by simp [matchTermPat, Bindings.bind, hl], ?_⟩
          intro y b hy
          rw [Bindings.lookup_cons] at hy
          split at hy
          · rename_i hxy
            subst hxy
            cases hy
            exact ⟨h.symm, ha⟩
          · exact hσ y b hy
  | fresh n => intro _ _ hG; simp [GTerm.freshFree] at hG
  | const c =>
      intro a σ _ _ hσ h
      cases a <;> simp [GTermPattern.encodeMetas] at h
      subst h
      exact ⟨σ, by simp [matchTermPat], hσ⟩
  | func f gs ih =>
      intro a σ hG ha hσ h
      cases a with
      | func g as =>
          simp only [GTermPattern.eval_func, GTermPattern.encodeMetas_func, GTerm.func.injEq] at h
          obtain ⟨rfl, hmap⟩ := h
          simp only [GTermPattern.freshFree_func, List.all_eq_true] at hG
          have key : ∀ (xs ys : List Sig.GTermPattern) (σ : Bindings Sig), (∀ x ∈ xs, x ∈ gs) →
              (∀ y ∈ ys, y.freshCeil ≤ off) → BindsEncoded off θ σ →
              xs.map (·.eval θ) = ys.map (·.encodeMetas off) →
              ∃ σ', matchTermPatList xs ys σ = some σ' ∧ BindsEncoded off θ σ' := by
            intro xs
            induction xs with
            | nil =>
                intro ys σ _ _ hσ h
                cases ys with
                | nil => exact ⟨σ, rfl, hσ⟩
                | cons _ _ => simp at h
            | cons x xs ihx =>
                intro ys σ hxs hy hσ h
                cases ys with
                | nil => simp at h
                | cons y ys =>
                    simp only [List.map_cons, List.cons.injEq] at h
                    have hx := hxs x List.mem_cons_self
                    obtain ⟨σ₁, h₁, hσ₁⟩ := ih x hx y σ (hG x hx) (hy y List.mem_cons_self)
                      hσ h.1
                    obtain ⟨σ₂, h₂, hσ₂⟩ := ihx ys σ₁ (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
                      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) hσ₁ h.2
                    exact ⟨σ₂, by simp [matchTermPatList, h₁, h₂], hσ₂⟩
          obtain ⟨σ', hm, hσ'⟩ := key gs as σ (fun _ h => h)
            (fun y hy => Nat.le_trans (GTermPattern.freshCeil_le_of_mem hy) ha) hσ hmap
          exact ⟨σ', by simp [matchTermPat, hm], hσ'⟩
      | _ => simp [GTermPattern.encodeMetas] at h

/-- `matchTermPat_of_encode`, argument by argument. -/
theorem matchTermPatList_of_encode {off : Nat} {θ : Sig.TermValuation} :
    ∀ (gs as : List Sig.GTermPattern) (σ : Bindings Sig), (∀ g ∈ gs, g.freshFree = true) →
      (∀ a ∈ as, a.freshCeil ≤ off) → BindsEncoded off θ σ →
      gs.map (·.eval θ) = as.map (·.encodeMetas off) →
      ∃ σ', matchTermPatList gs as σ = some σ' ∧ BindsEncoded off θ σ'
  | [], [], σ, _, _, hσ, _ => ⟨σ, rfl, hσ⟩
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | g :: gs, a :: as, σ, hg, ha, hσ, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨σ₁, h₁, hσ₁⟩ := matchTermPat_of_encode g a σ (hg g List.mem_cons_self)
        (ha a List.mem_cons_self) hσ h.1
      obtain ⟨σ₂, h₂, hσ₂⟩ := matchTermPatList_of_encode gs as σ₁
        (fun x hx => hg x (List.mem_cons_of_mem _ hx))
        (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hσ₁ h.2
      exact ⟨σ₂, by simp [matchTermPatList, h₁, h₂], hσ₂⟩

/-- No bindings agree with every valuation. -/
theorem bindsEncoded_nil (off : Nat) (θ : Sig.TermValuation) : BindsEncoded off θ ([] : Bindings Sig) :=
  fun _ _ h => by simp [Bindings.lookup] at h

/-! ## Fresh names of a substituted pattern -/

/-- `init` is at most the `max` fold from it. -/
theorem foldl_max_ge_init : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a
  | [], _ => Nat.le_refl _
  | x :: l, a => Nat.le_trans (Nat.le_max_left a x) (foldl_max_ge_init l (max a x))

/-- Every member is at most the `max` fold. -/
theorem foldl_max_ge_of_mem : ∀ {l : List Nat} {x : Nat} (a : Nat), x ∈ l → x ≤ l.foldl max a
  | [], _, _, h => absurd h List.not_mem_nil
  | y :: l, x, a, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_trans (Nat.le_max_right a x) (foldl_max_ge_init l (max a x))
      · exact foldl_max_ge_of_mem (max a y) h

/-- The fresh names of a substituted pattern are its own and those of the substitutes of its
metavariables. -/
theorem freshCeil_subst_le {σ : TermMetaId → Sig.GTermPattern} {b : Nat} :
    ∀ p : Sig.GTermPattern, p.freshCeil ≤ b → (∀ m ∈ p.metas, (σ m).freshCeil ≤ b) →
      (p.subst σ).freshCeil ≤ b := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _ h; simpa using h m (by simp)
  | fresh _ | const _ => intro h _; simpa using h
  | func f args ih =>
      intro hp hm
      simp only [GTermPattern.subst_func]
      show GTerm.freshCeilList (args.map (·.subst σ)) ≤ b
      have key : ∀ xs : List Sig.GTermPattern, (∀ x ∈ xs, x ∈ args) →
          GTerm.freshCeilList (xs.map (·.subst σ)) ≤ b := by
        intro xs
        induction xs with
        | nil => intro _; exact Nat.zero_le _
        | cons x xs ihx =>
            intro hxs
            have hx := hxs x List.mem_cons_self
            simp only [List.map_cons, GTerm.freshCeilList]
            refine Nat.max_le.mpr ⟨ih x hx (Nat.le_trans (GTermPattern.freshCeil_le_of_mem hx) hp)
              fun m h => hm m ?_, ihx fun z hz => hxs z (List.mem_cons_of_mem _ hz)⟩
            simp only [GTermPattern.metas_func, List.mem_flatMap]
            exact ⟨x, hx, h⟩
      exact key args fun _ h => h

/-! ## The closer of irreducible applications reads a rewriting match -/

/-- **An irreducible application whose resolved arguments a variant that rewrites it matches closes
the leaf** (`irreducibleClash`). -/
theorem leafCloses_of_rewritingVariant {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {f : Sig.FunSym} {ps : List Sig.GTermPattern}
    (hi : Constraint.irreducible (.func f ps) ∈ ctx)
    (hrw : rewritingVariant registry.theory
      (closeUnderDefs (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) (atomMetas (readCtx ctx)))
      ((irreducibleApps (readCtx ctx)).map (resolvedIn registry ctx)) f
        (ps.map (resolvedIn registry ctx)) = true) :
    leafCloses registry ctx = true := by
  have hmem : GTermPattern.func f ps ∈ irreducibleApps (readCtx ctx) :=
    List.mem_filterMap.mpr ⟨_, Ctx.mem_expand_of_mem hi rfl, rfl⟩
  have hclash : irreducibleClash registry (readCtx ctx) = true := by
    unfold irreducibleClash
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.any_eq_true,
      List.mem_map]
    refine ⟨List.ne_nil_of_mem hmem, _, ⟨_, hmem, rfl⟩, ?_⟩
    rw [show resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.func f ps) =
          .func f (ps.map (resolvedIn registry ctx)) from resolveN_func_map _ f ps]
    simp only [Bool.or_eq_true]
    exact .inr hrw
  rw [leafCloses_eq]
  simp [hclash]

end Tamalean.Metatheory.Refutation.Search
