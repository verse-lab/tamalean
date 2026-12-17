module

public import Tamalean.Metatheory.Search.LaidCriteria
public import Tamalean.Metatheory.Search.RenamingKeeps
import Tamalean.Metatheory.Search.VariableCarry
import Tamalean.Metatheory.Theory.FreshSubstSound
import Tamalean.Metatheory.Normalized.WellFormed
import Tamalean.Metatheory.Normalized.ConstructorLaws
public import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Proof.Checker.RedundancyPairingSound

/-!
# A `coerce` premise keeps its head on the trace read off a leaf

Pairing asks that no `coerce` concludes the `KU` of a pair (Tamarin's `illegalCoerce`,
`lib/theory/src/Theory/Constraint/Solver/Goals.hs:364`).
The forbidden pattern `illegalCoerce` reads a `coerce`'s `KD` premise as the leaf has it: a
variable premise after the leaf's definitions, in normal form (`resolveNorm`), and an application
premise as it stands, since a substitution keeps an application's head
(`resolvesTransparent`).  The trace read off a leaf concludes the normal form of the premise's
value under the construction's names (`SolvedForm.valuation`).  Over a carrier that is not
argument-wise at every constructor the two could differ: an application of `exp` can normalize to
a pair, `exp(<'a', 'b'>, one)` to `<'a', 'b'>`.  This file shows that they do not differ where the
forbidden pattern reads:

* **The head of a value is the head of the open normal form** (`normPat_func_of_eval`): where a
  pattern without destructors has, under the construction's names, a value whose normal form is an
  application of a head at which the carrier is argument-wise, its open normal form (`normPat`) is
  an application of that head too.  The construction's names are a renaming of the encoding's
  atoms into names the pattern does not mention, and a generic carrier reflects equality of normal
  forms under such a renaming (`Normalization.Generic`); the value, renamed back
  (`Normalization.unrename`), is an application of the head, whose normal form keeps it, and the
  open-comparison law carries the equality to the encoding the open normal form reads
  (`GTheory.freshSubstStable`).
* **No `coerce` of a leaf in normal form, whose application premises the definitions leave alone,
  collapses to a transparent application** (`SolvedLaid.not_collapsed`).  A variable premise is
  read by the forbidden pattern in normal form after the definitions, which has the value's head
  (above), so a transparent value meets the pattern, which closes the leaf.  An application
  premise is in normal form, as the checker writes every node (`Ctx.Normal`), and is its own
  resolution, so its head is its open normal form's, which is the value's.

The search leaves an application premise as the definitions resolve it at every leaf without a
move that meets its sort conditions (`param_resolved_of_eager`, `Completeness.lean`), so a leaf the
completeness statements read has no collapsed premise (`not_coerceCollapsed`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Normalization
open Tamalean.Engine Tamalean.Engine.Normalization

open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)

variable {TSig : GTermSignature} [Destructors TSig]

/-- The renaming back of an application renames its arguments back. -/
theorem unrename_func (σ : Nat → GTerm TSig) (f : TSig.FunSym) (args : List (GTerm TSig)) :
    unrename σ (.func f args) = .func f (args.map (unrename σ)) := by
  unfold unrename
  rw [renameAtoms_func]

/-- **The renaming back, put back in, gives the term back**, where every fresh name of the term is
one the renaming gives: an atom the renaming gives becomes its preimage, which the renaming takes
back to it, and a public name it does not give stays. -/
theorem substFresh_unrename {σ : Nat → GTerm TSig} :
    ∀ u : GTerm TSig, (∀ n, (GTerm.fresh n).IsSubterm u → ∃ k, σ k = .fresh n) →
      (unrename σ u).substFresh σ = u := by
  classical
  intro u
  induction u using GTerm.inductionOn with
  | fresh n =>
      intro h
      have hex := h n (.refl _)
      simp only [unrename, renameAtoms_fresh]
      rw [dite_eq_left hex, GTerm.substFresh_fresh]
      exact hex.choose_spec
  | const c =>
      intro _
      simp only [unrename, renameAtoms_const]
      by_cases hex : ∃ k, σ k = .const c
      · rw [dite_eq_left hex, GTerm.substFresh_fresh]
        exact hex.choose_spec
      · rw [dite_eq_right hex, GTerm.substFresh_const]
  | func f args ih =>
      intro h
      rw [unrename_func, GTerm.substFresh_func, List.map_map]
      congr 1
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun a ha => ih a ha fun n hn => h n (.func ha hn)

/-- **The renaming back leaves no public name the renaming gives**: such a name becomes a fresh
atom. -/
theorem not_image_of_mem_termConsts_unrename {σ : Nat → GTerm TSig} {c : String} :
    ∀ u : GTerm TSig, c ∈ termConsts (unrename σ u) → ∀ k, σ k ≠ .const c := by
  classical
  intro u
  induction u using GTerm.inductionOn with
  | fresh n =>
      intro h
      simp only [unrename, renameAtoms_fresh] at h
      split at h <;> simp [termConsts] at h
  | const c' =>
      intro h k hk
      simp only [unrename, renameAtoms_const] at h
      split at h
      · simp [termConsts] at h
      · rename_i hex
        simp only [termConsts, List.mem_singleton] at h
        subst h
        exact hex ⟨k, hk⟩
  | func f args ih =>
      intro h
      rw [unrename_func, termConsts_func] at h
      obtain ⟨a, ha, hca⟩ := List.mem_flatMap.mp h
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      exact ih a' ha' hca

/-- The renaming back of a term without destructors applies no destructor: it renames atoms into
atoms. -/
theorem constructorOnly_unrename {σ : Nat → GTerm TSig} :
    ∀ u : GTerm TSig, u.constructorOnly = true → (unrename σ u).constructorOnly = true := by
  classical
  intro u
  induction u using GTerm.inductionOn with
  | fresh n =>
      intro _
      simp only [unrename, renameAtoms_fresh]
      split <;> rfl
  | const c =>
      intro _
      simp only [unrename, renameAtoms_const]
      split <;> rfl
  | func f args ih =>
      intro h
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [unrename_func, GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
      refine ⟨h.1, fun a ha => ?_⟩
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      exact ih a' ha' (h.2 a' ha')

/-- **A fresh name of a term with atoms put in for its fresh atoms is one of the atoms put in.** -/
theorem exists_of_fresh_subterm_substFresh {σ : Nat → GTerm TSig}
    (hatom : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) {n : Nat} :
    ∀ s : GTerm TSig, (GTerm.fresh n).IsSubterm (s.substFresh σ) → ∃ k, σ k = .fresh n := by
  intro s
  induction s using GTerm.inductionOn with
  | fresh k =>
      intro h
      rw [GTerm.substFresh_fresh] at h
      rcases hatom k with ⟨m, hm⟩ | ⟨c, hc⟩
      · rw [hm] at h
        cases h
        exact ⟨k, hm⟩
      · rw [hc] at h
        cases h
  | const c =>
      intro h
      rw [GTerm.substFresh_const] at h
      cases h
  | func f args ih =>
      intro h
      rw [GTerm.substFresh_func] at h
      obtain ⟨y, hy, hs⟩ := GTerm.IsSubterm.fresh_func h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact ih a ha hs

end Tamalean.Metatheory.Normalization

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The head of a value under the construction's names is the head of the open normal form**,
at a head at which the carrier is argument-wise, over a generic carrier that invents no name and
has the construction laws, where the names are faithful (`OpenNamesFaithful`): a pattern `r`
without destructors, within the leaf's names, whose value's normal form is an application of such
a head `f`, has an open normal form (`normPat`) that applies `f` to as many arguments.

The value is the encoding of `r` at the offset of its fresh names with the names put in for the
encoding's atoms, an injective renaming into names `r` does not mention.  The value's normal form,
renamed back, is an application of `f` whose renaming is the normal form, as the normal form
invents no name; so the genericity of the carrier gives the encoding of `r` the normal form of
that application, which keeps the head `f`.  The open-comparison law carries the equality to the
encoding the open normal form reads (`encodeMetas_substFresh_encode`).  Over Diffie–Hellman:
`exp(?0, ?1)` has the value `exp(~5, ~6)` under fresh names, never a pair; a pattern whose value is
a pair, `exp(<?0, ?1>, one)` say, has the pair `<?0, ?1>` as its open normal form. -/
theorem normPat_func_of_eval {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (hgen : Normalization.Generic registry.theory.normTerm) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hfaith : OpenNamesFaithful registry ctx)
    {r : Sig.GTermPattern} (hco : r.constructorOnly = true) (hwf : r.wellFormed = true)
    (hrw : PatWithin (openBase registry ctx) (usedNames registry ctx) r)
    {f : Sig.FunSym} (hf : registry.theory.argwise f = true) {args : List Sig.GTerm}
    (h : registry.theory.normTerm (r.eval (openNames registry ctx)) = .func f args) :
    ∃ qs, normPat registry.theory r = .func f qs ∧ qs.length = args.length := by
  classical
  -- the encoding at the offset of `r`'s fresh names, and the renaming into the names
  have hoff : r.freshCeil ≤ openBase registry ctx := hrw.1
  have hfb := GTermPattern.freshBelow_of_freshCeil_le r (Nat.le_refl r.freshCeil)
  let σ : Nat → Sig.GTerm := fun n =>
    if r.freshCeil ≤ n then openNames registry ctx ⟨n - r.freshCeil⟩ else .fresh n
  have hea : (r.encodeMetas r.freshCeil).substFresh σ = r.eval (openNames registry ctx) :=
    GTermPattern.encodeMetas_substFresh _ _ r hfb
  have hinj : ∀ k k', σ k = σ k' → k = k' := by
    intro k k' hk
    simp only [σ] at hk
    by_cases h1 : r.freshCeil ≤ k <;> by_cases h2 : r.freshCeil ≤ k' <;>
      simp only [h1, h2, ↓reduceIte] at hk
    · have := hfaith.1 _ _ hk
      simp only [TermMetaId.mk.injEq] at this
      omega
    · rcases openNames_cases registry ctx ⟨k - r.freshCeil⟩ with ⟨c, hc⟩ | hc <;>
        rw [hc] at hk <;> cases hk
      omega
    · rcases openNames_cases registry ctx ⟨k' - r.freshCeil⟩ with ⟨c, hc⟩ | hc <;>
        rw [hc] at hk <;> cases hk
      omega
    · cases hk; rfl
  have hatom : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c := by
    intro k
    simp only [σ]
    split
    · rcases openNames_cases registry ctx ⟨k - r.freshCeil⟩ with ⟨c, hc⟩ | hc
      · exact .inr ⟨c, hc⟩
      · exact .inl ⟨_, hc⟩
    · exact .inl ⟨k, rfl⟩
  -- the value applies no destructor and is well formed, and so is its normal form
  have hθco : ∀ m, (openNames registry ctx m).constructorOnly = true := fun m => by
    rcases openNames_cases registry ctx m with ⟨c, hc⟩ | hc <;> rw [hc] <;> rfl
  have hθwf : ∀ m, (openNames registry ctx m).wellFormed = true := fun m => by
    rcases openNames_cases registry ctx m with ⟨c, hc⟩ | hc <;> rw [hc] <;> rfl
  have hvco := GTermPattern.eval_constructorOnly hθco r hco
  have hvwf := GTermPattern.wellFormed_eval r hwf fun m _ => hθwf m
  have huco : (GTerm.func f args : Sig.GTerm).constructorOnly = true := by
    rw [← h]; exact (hL.constructible _ hvco hvwf).1
  -- every fresh name of the normal form is one the renaming gives
  have hfr : ∀ n, (GTerm.fresh n).IsSubterm (.func f args : Sig.GTerm) → ∃ k, σ k = .fresh n := by
    intro n hn
    have hn' := hK.fresh_subterm _ hvco (h ▸ hn)
    rw [← hea] at hn'
    exact Normalization.exists_of_fresh_subterm_substFresh hatom _ hn'
  -- the normal form, renamed back
  have hst : (Normalization.unrename σ (.func f args)).substFresh σ = .func f args :=
    Normalization.substFresh_unrename _ hfr
  have hn := hgen σ hinj hatom (r.encodeMetas r.freshCeil) (Normalization.unrename σ (.func f args))
    (GTermPattern.constructorOnly_encodeMetas _ r hco)
    (Normalization.constructorOnly_unrename _ huco)
    (fun k c hk => by
      refine ⟨?_, fun hm => Normalization.not_image_of_mem_termConsts_unrename _ hm k hk⟩
      simp only [σ] at hk
      split at hk
      · have hnot := hfaith.2 _ c hk
        rw [termConsts_encodeMetas]
        exact fun hm => hnot (hrw.2 c hm)
      · cases hk)
    (by rw [hea, hst, ← h, registry.theory.normTerm_idempotent])
  -- carried to the encoding the open normal form reads
  have hρ := registry.theory.freshSubstStable (fun a => .fresh (if r.freshCeil ≤ a then
    OpenAtom.metaVar (a - r.freshCeil) else OpenAtom.name a).toNat) _ _ hn
  rw [GTermPattern.encodeMetas_substFresh_encode _ r hfb, Normalization.unrename_func,
    GTerm.substFresh_func, registry.theory.argwise_sound f hf] at hρ
  unfold normPat
  rw [hρ, GTermPattern.decode_func]
  exact ⟨_, rfl, by simp⟩

/-- **No `coerce` of a leaf collapses to a transparent application**, where the leaf is in normal
form (`Ctx.Normal`) and its definitions leave its `coerce` premises that are applications alone,
over a generic carrier that invents no name and has the construction laws, with faithful names and
the forbidden pattern of pairing (`illegalCoerceShape`) among the criteria's, which does not close
the leaf.  This is what `SolvedLaid.noTransparentCoerce_or_collapsed` leaves (its right
disjunct):

* a premise that is a variable resolves to a pattern whose open normal form has the value's head
  (`normPat_func_of_eval`); the forbidden pattern reads it in normal form after the definitions
  (`resolveNorm`, `normNodeTerm_eq_normPat`), so a transparent value meets it;
* a premise that is an application is its own resolution, and, as the checker writes a node, its
  own normal form (`normNodeTerm_inst_of_normal`); its head is that of its open normal form, which
  is the value's, so a transparent value makes its head transparent, which is argument-wise.

So the forbidden pattern reads each premise with the head of its value.  Over Diffie–Hellman, the
premise `?2` with `?2 = exp(?3, ?4)` and `?3 = exp(<?0, ?1>, inv(?4))` resolves to
`exp(exp(<?0, ?1>, inv(?4)), ?4)`, whose normal form `<?0, ?1>` the forbidden pattern reads. -/
theorem SolvedLaid.not_collapsed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
    {cert : Certificate Sig} (h : SolvedLaid registry X cert)
    (hgen : Normalization.Generic registry.theory.normTerm) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hfaith : OpenNamesFaithful registry X)
    (hnorm : Ctx.Normal registry.theory X)
    (hres : ∀ s n f qs, Constraint.node s n ∈ X → n.rule = AttackerRules.coerce Sig →
      n.premise? 0 = some (.KD (.func f qs)) →
      resolveN (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) (.func f qs) = .func f qs)
    {D : CriteriaData Sig} {heads : List (TransparentHead registry)}
    (htr : D.transparent = heads.map fun h => (h.f, h.arity))
    (hic : ForbiddenPattern.resolvedStepCheck registry.theory (illegalCoerceShape registry heads) ∈
      D.patterns)
    (hpat : patternCloses D X = false) :
    ¬ ∃ s n w f ps, Constraint.node s n ∈ X ∧ n.rule = AttackerRules.coerce Sig ∧
        n.premise? 0 = some (.KD w) ∧
        resolveN (ctxDefs registry.theory (readCtx X))
          ((ctxDefs registry.theory (readCtx X)).length + 1) w = .func f ps ∧
        registry.theory.argwise f = false ∧
        transparentB D.transparent
          (registry.theory.normTerm (w.eval (valuation registry X))) = true := by
  rintro ⟨s, n, w, f, ps, hn, hR, hl, hrs, hf, htt⟩
  -- the value is a transparent application, at a head that is argument-wise
  obtain ⟨g, args, hga⟩ : ∃ g args,
      registry.theory.normTerm (w.eval (valuation registry X)) = .func g args := by
    cases hv : registry.theory.normTerm (w.eval (valuation registry X)) with
    | func g args => exact ⟨g, args, rfl⟩
    | _ => rw [hv] at htt; simp [transparentB] at htt
  have hmem : (g, args.length) ∈ heads.map fun h => (h.f, h.arity) := by
    rw [← htr]; rw [hga] at htt; simpa [transparentB] using htt
  obtain ⟨hd, hhd, hhe⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at hhe
  have hg : registry.theory.argwise g = true := hhe.1 ▸ hd.ok'.2.1
  -- the premise and its resolution apply no destructor, are well formed, within the leaf's names
  have hwc : w.constructorOnly = true := h.kd_premise_constructorOnly hn hl
  have hww : w.wellFormed = true := GTermPattern.wellFormed_of_scope (by
    simpa using Node.premise_passes (h.shape _ hn) (kd_mem_premises hl))
  have hwσ : w = n.σ GTermPattern.x_id := by
    have : n.premise? 0 = some (.KD (n.σ GTermPattern.x_id)) := by
      simp [Checker.Node.premise?, hR, AttackerRules.coerce, GFact.subst]
    rw [hl] at this
    simpa using this
  have hwin : PatWithin (openBase registry X) (usedNames registry X) w :=
    patWithin_of_constraintArgs registry hn (by
      simp [constraintArgs, hR, AttackerRules.coerce, hwσ])
  have hdefs : ∀ d ∈ ctxDefs registry.theory (readCtx X),
      PatWithin (openBase registry X) (usedNames registry X) d.2 :=
    patWithin_ctxDefs registry.theory fun a b hab =>
      ⟨patWithin_of_mem_readCtx registry hab (by simp [constraintArgs, formulaArgs]),
        patWithin_of_mem_readCtx registry hab (by simp [constraintArgs, formulaArgs])⟩
  set r := resolveN (ctxDefs registry.theory (readCtx X))
    ((ctxDefs registry.theory (readCtx X)).length + 1) w with hr
  have hrc : r.constructorOnly = true := h.shape.expand.resolveN_constructorOnly registry.theory _ hwc
  have hrwf : r.wellFormed = true := h.shape.expand.resolveN_wellFormed registry.theory _ hww
  have hrw : PatWithin (openBase registry X) (usedNames registry X) r :=
    patWithin_resolveN hdefs _ w hwin
  rw [eval_valuation_leaf, ← hr] at hga
  obtain ⟨qs, hqs, hlq⟩ := normPat_func_of_eval hgen hK hL hfaith hrc hrwf hrw hg hga
  cases hw : w with
  | metaVar m =>
      -- the forbidden pattern reads the variable in normal form after the definitions
      have hcl : ForbiddenPattern.resolvedStepCheck registry.theory
          (illegalCoerceShape registry heads) (LeafView.of X) X = true := by
        unfold ForbiddenPattern.resolvedStepCheck
        refine List.any_eq_true.mpr ⟨_, hn, ?_⟩
        simp only [illegalCoerceShape, hR, decide_true, Bool.true_and, Bool.or_eq_true,
          List.any_eq_true]
        refine .inr ⟨.KD w, List.mem_flatMap.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hn, by simp⟩,
          List.mem_filter.mpr ⟨kd_mem_premises hl, rfl⟩⟩, ?_⟩
        change resolvesTransparent registry heads
          (resolveNorm registry.theory (ctxDefs registry.theory (readCtx X))) w = true
        have hrn : resolveNorm registry.theory (ctxDefs registry.theory (readCtx X)) w =
            .func g qs := by
          rw [resolveNorm, ← hr, normNodeTerm_eq_normPat hK hL hrc hrwf, hqs]
        rw [hw] at hrn ⊢
        simp only [resolvesTransparent, hrn, transparentPattern, List.any_eq_true,
          Bool.and_eq_true, beq_iff_eq]
        exact ⟨hd, hhd, hhe.1, by rw [hlq, hhe.2]⟩
      have : patternCloses D X = true := List.any_eq_true.mpr ⟨_, hic, hcl⟩
      rw [hpat] at this
      cases this
  | func f' qs' =>
      -- an application premise is its own resolution and its own normal form
      have hself : r = w := by rw [hr, hw]; exact hres s n f' qs' hn hR (hw ▸ hl)
      have hinst : w ∈ n.inst := by
        rw [hwσ] at hw ⊢
        simp only [Checker.Node.σ] at hw ⊢
        by_cases hlt : GTermPattern.x_id.val < n.inst.length
        · rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hw; cases hw
      have hnn : normNodeTerm registry.theory w = w := normNodeTerm_inst_of_normal (hnorm _ hn) hinst
      rw [normNodeTerm_eq_normPat hK hL hwc hww, ← hself, hqs, hrs] at hnn
      simp only [GTerm.func.injEq] at hnn
      rw [← hnn.1, hg] at hf
      cases hf
  | fresh k =>
      rw [hr, hw] at hrs
      rw [resolveN_eq_subst, GTermPattern.subst_fresh] at hrs
      simp at hrs
  | const c =>
      rw [hr, hw] at hrs
      rw [resolveN_eq_subst, GTermPattern.subst_const] at hrs
      simp at hrs

end Tamalean.Metatheory.Refutation.SolvedForm
