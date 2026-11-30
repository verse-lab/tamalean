module

public import Tamalean.Core.Search.FormulasHold
public import Tamalean.Core.Search.Invariant.NormalConditions
import Tamalean.Core.Search.EncodedMatch
import Tamalean.Core.Theory.FreshSubstSound
import Tamalean.Core.Search.Invariant.Shape
import Tamalean.Core.Proof.Constraints.IrreducibleSound

/-!
# The normal-form conditions of a solved leaf on the built trace

The solved check accepts a normal-form condition `irreducible p` (or `irreducibleAC p`) of a leaf
at its own values (`SolvedForm.equationFailure`): each variable of `p` gets what the leaf's
definitions resolve it to, with the variables they leave open read as fresh atoms from an offset
on, normalized.  The trace built from the leaf gives those variables other names
(`SolvedForm.openNames`): fresh names above every name of the leaf, and primed public names `A'`,
`B'`, … for those the leaf sorts public.  So the construction's values are the check's under an
injective renaming of atoms, each renamed value normalized again.

Whether the instance is a normal form need not survive such a renaming: Diffie–Hellman sorts the
factors of a product by an order of terms in which every fresh name comes before every public
name, so `mult(~0, ~1)` is a normal form and its renaming `mult('A'', ~5)` is not.  Plain
equivariance is not what holds.  What the realization reads is a property of the carrier at the
condition's head, **renaming keeps a normal application** (`Normalization.RenamingKeeps`): an
application of normal forms that is its own normal form (or, for `irreducibleAC`, whose normal form
is its canonical arrangement) stays so after its arguments are renamed and normalized again.  At a
symbol at which the carrier is argument-wise it holds (`Normalization.RenamingKeeps.of_argwise`).

Over every carrier, a normal-form condition of a leaf the check accepts holds on the built trace
wherever the carrier has that property at the condition's head
(`SolvedForm.SolvedPre.holdsB_irreducible`, `SolvedForm.SolvedPre.holdsB_irreducibleAC`): the
condition is an application whose arguments have normal-form instances (`evalNormal`, the
invariant's `Invariant.normalConditions`), and the instance of each argument on the built trace is
the renaming of the check's instance, normalized.
-/

public section

namespace Tamalean.Core.Normalization

open Tamalean.Core.Refutation.SolvedForm (termConsts)

variable {TSig : GTermSignature}

/-- **Renaming keeps a normal application at `f`**, up to `C`: where the application of `f` to the
normal forms of terms `us` without destructors is a normal form up to `C` (`N t = C t`), so is its
application to the normal forms of the terms' renamings, under an injective renaming of fresh
atoms into names the terms do not mention, fresh or public.  With `C` the identity, the condition
`irreducible` reads it; with the canonical arrangement of AC factors, `irreducibleAC`.  The
renaming's hypotheses are those of genericity (`Generic`). -/
@[expose] def RenamingKeeps (N C : GTerm TSig → GTerm TSig) (f : TSig.FunSym) : Prop :=
  ∀ σ : Nat → GTerm TSig, (∀ k k', σ k = σ k' → k = k') →
    (∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) →
    ∀ us : List (GTerm TSig), (∀ u ∈ us, u.constructorOnly = true) →
      (∀ k c, σ k = .const c → c ∉ us.flatMap termConsts) →
      N (.func f (us.map N)) = C (.func f (us.map N)) →
      N (.func f (us.map fun u => N (u.substFresh σ))) =
        C (.func f (us.map fun u => N (u.substFresh σ)))

end Tamalean.Core.Normalization

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **At a symbol at which the carrier is argument-wise, renaming keeps a normal application**:
the normal form of an application there is the application to its arguments' normal forms. -/
theorem _root_.Tamalean.Core.Normalization.RenamingKeeps.of_argwise (T : GTheory Sig) {f : Sig.FunSym}
    (hf : T.argwise f = true) : Normalization.RenamingKeeps T.normTerm id f := by
  intro σ _ _ us _ _ _
  rw [T.argwise_sound f hf, List.map_map]
  simp only [id, Function.comp_def, T.normTerm_idempotent]

/-- **An instance under normalized values is the normal form of the instance**, for a pattern of
metavariables, names and applications at which the carrier is argument-wise (`evalNormal`). -/
theorem eval_normTerm_of_evalNormal (T : GTheory Sig) (θ : Sig.TermValuation) :
    ∀ q : Sig.GTermPattern, evalNormal T q = true →
      q.eval (fun m => T.normTerm (θ m)) = T.normTerm (q.eval θ) := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar m => intro _; rfl
  | fresh n => intro _; exact (T.atomsFixed.1 n).symm
  | const c => intro _; exact (T.atomsFixed.2 c).symm
  | func f args ih =>
      intro h
      rw [evalNormal_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [GTermPattern.eval_func, GTermPattern.eval_func, T.argwise_sound f h.1, List.map_map]
      congr 1
      exact List.map_congr_left fun a ha => ih a ha (h.2 a ha)

end Tamalean.Core.Refutation.Search

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-- A fold of `max` stays below a bound its start and its values stay below. -/
theorem foldl_max_le {b : Nat} : ∀ (l : List Nat) (a : Nat), a ≤ b → (∀ x ∈ l, x ≤ b) →
    l.foldl max a ≤ b
  | [], _, ha, _ => ha
  | x :: l, a, ha, hl => by
      simp only [List.foldl_cons]
      exact foldl_max_le l _ (Nat.max_le.mpr ⟨ha, hl x List.mem_cons_self⟩)
        fun y hy => hl y (List.mem_cons_of_mem _ hy)

/-- **The renaming of the check's atoms into the construction's names**: an atom from `off` on is
the encoding of a variable, which gets its open name; an atom below is a name of the leaf, which
stays. -/
@[expose] def openRenaming (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (off : Nat) :
    Nat → Sig.GTerm :=
  fun n => if off ≤ n then openNames registry ctx ⟨n - off⟩ else .fresh n

/-- **The renaming is injective** where the offset is below the construction's base and its names
are faithful. -/
theorem openRenaming_injective {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {off : Nat}
    (hfaith : OpenNamesFaithful registry ctx) (hoff : off ≤ openBase registry ctx) :
    ∀ k k', openRenaming registry ctx off k = openRenaming registry ctx off k' → k = k' := by
  intro k k' hk
  simp only [openRenaming] at hk
  by_cases h1 : off ≤ k <;> by_cases h2 : off ≤ k' <;> simp only [h1, h2, ↓reduceIte] at hk
  · have := hfaith.1 _ _ hk
    simp only [TermMetaId.mk.injEq] at this
    omega
  · rcases openNames_cases registry ctx ⟨k - off⟩ with ⟨c, hc⟩ | hc <;>
      simp only [hc] at hk <;> cases hk
    simp only at *; omega
  · rcases openNames_cases registry ctx ⟨k' - off⟩ with ⟨c, hc⟩ | hc <;>
      simp only [hc] at hk <;> cases hk
    simp only at *; omega
  · cases hk; rfl

/-- The renaming gives atoms. -/
theorem openRenaming_atoms (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (off : Nat) (k : Nat) :
    (∃ n, openRenaming registry ctx off k = .fresh n) ∨
      ∃ c, openRenaming registry ctx off k = .const c := by
  simp only [openRenaming]
  split
  · rcases openNames_cases registry ctx ⟨k - off⟩ with ⟨c, hc⟩ | hc
    · exact .inr ⟨c, hc⟩
    · exact .inl ⟨_, hc⟩
  · exact .inl ⟨k, rfl⟩

/-- The public names the renaming gives are none the leaf or the rules mention. -/
theorem openRenaming_const {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {off : Nat}
    (hfaith : OpenNamesFaithful registry ctx) {k : Nat} {c : String}
    (hk : openRenaming registry ctx off k = .const c) : c ∉ usedNames registry ctx := by
  simp only [openRenaming] at hk
  split at hk
  · exact hfaith.2 _ c hk
  · cases hk

/-- **The carrier keeps a normal application under renaming at the head of every normal-form
condition of `ctx`** (`Normalization.RenamingKeeps`): with the identity at a condition
`irreducible`, with the canonical arrangement of AC factors at a condition `irreducibleAC`.  What
the realization of a solved leaf reads of the carrier for its normal-form conditions
(`SolvedPre.holdsB_irreducible`, `SolvedPre.holdsB_irreducibleAC`).  A context without a
normal-form condition has it (`NormalHeadsKept.of_noNormalForm`). -/
@[expose] def NormalHeadsKept (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Prop :=
  (∀ f ps, Constraint.irreducible (.func f ps) ∈ ctx →
    Normalization.RenamingKeeps registry.theory.normTerm id f) ∧
  ∀ f ps, Constraint.irreducibleAC (.func f ps) ∈ ctx →
    Normalization.RenamingKeeps registry.theory.normTerm registry.theory.acCanon f

/-- A context without a normal-form condition has the law at the head of each, vacuously. -/
theorem NormalHeadsKept.of_noNormalForm {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : NoNormalFormCondition ctx) : NormalHeadsKept registry ctx :=
  ⟨fun _ _ hc => absurd hc (h _).1, fun _ _ hc => absurd hc (h _).2⟩

section Realization

variable {registry : GRuleRegistry Sig} {X : Ctx Sig} {cert : Certificate Sig}

/-- **A normal-form condition of a leaf the check accepts, on the trace built from it**, up to `C`:
over every carrier, where the construction's names are faithful (`OpenNamesFaithful`), the
condition's pattern is an application `f(ps)` whose arguments have normal-form instances
(`evalNormal`), and the carrier keeps a normal application at `f` under renaming
(`Normalization.RenamingKeeps`).  The check's instance is `f` applied to the normal forms of the
arguments' resolutions with the open variables encoded as fresh atoms from its offset on; on the
built trace each argument's instance is the normal form of the same encoding with the
construction's names put in for those atoms (`openRenaming`). -/
theorem SolvedPre.renamed_normal (h : SolvedPre registry X cert)
    (hfaith : OpenNamesFaithful registry X) {C : Sig.GTerm → Sig.GTerm} {f : Sig.FunSym}
    {ps : List Sig.GTermPattern} (hmem : (Constraint.irreducible (.func f ps) ∈ X ∨
      Constraint.irreducibleAC (.func f ps) ∈ X))
    (hps : ∀ a ∈ ps, evalNormal registry.theory a = true)
    (hlaw : Normalization.RenamingKeeps registry.theory.normTerm C f)
    {tv : Sig.TermValuation}
    (htv : ∀ m ∈ (GTermPattern.func f ps).metas, tv m = valuation registry X m)
    (hcheck : let v := leafView registry X cert
      let p : Sig.GTermPattern := .func f ps
      let off := (p.metas.map fun m => (v.res (.metaVar m)).freshCeil).foldl max p.freshCeil
      let nv : Sig.TermValuation := fun m =>
        registry.theory.normTerm ((v.res (.metaVar m)).encodeMetas off)
      registry.theory.normTerm (p.eval nv) = C (p.eval nv)) :
    registry.theory.normTerm ((GTermPattern.func f ps).eval fun m => registry.theory.normTerm (tv m)) =
      C ((GTermPattern.func f ps).eval fun m => registry.theory.normTerm (tv m)) := by
  set T := registry.theory
  set v := leafView registry X cert
  set p : Sig.GTermPattern := .func f ps
  set off := (p.metas.map fun m => (v.res (.metaVar m)).freshCeil).foldl max p.freshCeil
  set σ := openRenaming registry X off
  -- the leaf's patterns, its definitions and the resolutions are within the construction's names
  have hcr : ∃ c ∈ readCtx X, p ∈ constraintArgs c := by
    rcases hmem with hc | hc
    · exact ⟨_, Ctx.mem_expand_of_mem hc rfl, by simp [constraintArgs, p]⟩
    · exact ⟨_, Ctx.mem_expand_of_mem hc rfl, by simp [constraintArgs, p]⟩
  obtain ⟨c₀, hc₀, hpc⟩ := hcr
  have hpw : PatWithin (openBase registry X) (usedNames registry X) p :=
    patWithin_of_mem_readCtx registry hc₀ hpc
  have hdefs : ∀ d ∈ v.defs, PatWithin (openBase registry X) (usedNames registry X) d.2 :=
    patWithin_ctxDefs registry.theory fun a b hab =>
      ⟨patWithin_of_mem_readCtx registry hab (by simp [constraintArgs, formulaArgs]),
        patWithin_of_mem_readCtx registry hab (by simp [constraintArgs, formulaArgs])⟩
  have hres : ∀ q, PatWithin (openBase registry X) (usedNames registry X) q →
      PatWithin (openBase registry X) (usedNames registry X) (v.res q) :=
    fun q hq => patWithin_resolveN hdefs _ q hq
  have hoff : off ≤ openBase registry X := by
    refine foldl_max_le _ _ hpw.1 fun x hx => ?_
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
    exact (hres _ ⟨Nat.zero_le _, by simp [patConsts]⟩).1
  -- the resolution of an argument, as a substitution
  have hsubst : ∀ q : Sig.GTermPattern, v.res q = q.subst fun m => v.res (.metaVar m) :=
    fun q => resolveN_eq_subst _ _ q
  have hmetas : ∀ a ∈ ps, ∀ m ∈ a.metas, m ∈ p.metas := fun a ha m hm => by
    simp only [p, GTermPattern.metas_func, List.mem_flatMap]
    exact ⟨a, ha, hm⟩
  have hceil : ∀ a ∈ ps, (v.res a).freshCeil ≤ off := fun a ha => by
    rw [hsubst]
    exact freshCeil_subst_le a
      (Nat.le_trans (GTermPattern.freshCeil_le_of_mem ha) (foldl_max_ge_init _ _))
      fun m hm => foldl_max_ge_of_mem _ (List.mem_map_of_mem (hmetas a ha m hm))
  have hco : ∀ a ∈ ps, (v.res a).constructorOnly = true := fun a ha => by
    have hpco : p.constructorOnly = true := by
      rcases hmem with hc | hc <;>
        · have := h.shape _ hc
          exact GTermPattern.constructorOnly_of_scope this
    simp only [p, GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hpco
    exact h.shape.expand.resolveN_constructorOnly registry.theory _ (hpco.2 a ha)
  -- the check's instance of an argument
  have hcheckArg : ∀ a ∈ ps, a.eval (fun m => T.normTerm ((v.res (.metaVar m)).encodeMetas off)) =
      T.normTerm ((v.res a).encodeMetas off) := fun a ha => by
    rw [eval_normTerm_of_evalNormal T _ a (hps a ha), hsubst a, GTermPattern.encodeMetas_eq_eval,
      GTermPattern.eval_subst]
    congr 1
    exact GTermPattern.eval_congr a fun m _ => GTermPattern.encodeMetas_eq_eval _ _
  -- the built trace's instance of an argument
  have htraceArg : ∀ a ∈ ps, a.eval (fun m => T.normTerm (tv m)) =
      T.normTerm (((v.res a).encodeMetas off).substFresh σ) := fun a ha => by
    have hsf : ((v.res a).encodeMetas off).substFresh σ = (v.res a).eval (openNames registry X) :=
      GTermPattern.encodeMetas_substFresh off (openNames registry X) (v.res a)
        (GTermPattern.freshBelow_of_freshCeil_le _ (hceil a ha))
    rw [eval_normTerm_of_evalNormal T tv a (hps a ha), hsf, hsubst a, GTermPattern.eval_subst]
    congr 1
    refine GTermPattern.eval_congr a fun m hm => ?_
    rw [htv m (hmetas a ha m hm), valuation]
    simp only [v, leafView, View.res]
    show _ = (resolveN (ctxDefs registry.theory (readCtx X))
      ((ctxDefs registry.theory (readCtx X)).length + 1) (.metaVar m)).eval _
    rw [ctxDefs_readCtx]
  have hcheck' := hcheck
  simp only at hcheck'
  have hargs : ps.map (fun a => a.eval fun m =>
      T.normTerm ((v.res (.metaVar m)).encodeMetas off)) =
      (ps.map fun a => (v.res a).encodeMetas off).map T.normTerm := by
    rw [List.map_map]
    exact List.map_congr_left fun a ha => hcheckArg a ha
  have htargs : ps.map (fun a => a.eval fun m => T.normTerm (tv m)) =
      (ps.map fun a => (v.res a).encodeMetas off).map fun u => T.normTerm (u.substFresh σ) := by
    rw [List.map_map]
    exact List.map_congr_left fun a ha => htraceArg a ha
  have hc' : T.normTerm (.func f ((ps.map fun a => (v.res a).encodeMetas off).map T.normTerm)) =
      C (.func f ((ps.map fun a => (v.res a).encodeMetas off).map T.normTerm)) := by
    rw [← hargs]
    simpa only [p, GTermPattern.eval_func] using hcheck'
  have hl := hlaw σ (openRenaming_injective hfaith hoff) (openRenaming_atoms registry X off)
    (ps.map fun a => (v.res a).encodeMetas off)
    (fun u hu => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      exact GTermPattern.constructorOnly_encodeMetas off _ (hco a ha))
    (fun k c hk hc => by
      obtain ⟨u, hu, hcu⟩ := List.mem_flatMap.mp hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      rw [termConsts_encodeMetas] at hcu
      have haw := (patWithin_func f ps).mp hpw a ha
      exact openRenaming_const hfaith hk ((hres a haw).2 c hcu)) hc'
  rw [GTermPattern.eval_func, htargs]
  exact hl

/-- **A condition `irreducible f(ps)` of a leaf the check accepts holds on the built trace**, over
every carrier that keeps a normal application at `f` under renaming
(`Normalization.RenamingKeeps` with the identity), where the construction's names are faithful and
the arguments have normal-form instances (`SolvedPre.renamed_normal`). -/
theorem SolvedPre.holdsB_irreducible (h : SolvedPre registry X cert)
    (hfaith : OpenNamesFaithful registry X) {f : Sig.FunSym} {ps : List Sig.GTermPattern}
    (hc : Constraint.irreducible (.func f ps) ∈ X)
    (hps : ∀ a ∈ ps, evalNormal registry.theory a = true)
    (hlaw : Normalization.RenamingKeeps registry.theory.normTerm id f)
    {tv : Sig.TermValuation}
    (htv : ∀ m ∈ (GTermPattern.func f ps).metas, tv m = valuation registry X m)
    (w : List (StepD Sig)) (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.irreducible (.func f ps)).holdsB registry w tv iv π = true := by
  have hE := h.noEquationFailure
  unfold equationFailure at hE
  rw [Option.map_eq_none_iff] at hE
  have hn := List.findSome?_eq_none_iff.mp hE _ (Ctx.mem_expand_of_mem hc rfl)
  simp only at hn
  split at hn
  · rename_i hok
    simp only [Constraint.holdsB, decide_eq_true_eq]
    exact h.renamed_normal hfaith (.inl hc) hps hlaw htv (beq_iff_eq.mp hok)
  · cases hn

/-- **A condition `irreducibleAC f(ps)` of a leaf the check accepts holds on the built trace**,
over every carrier that keeps an application whose normal form is its canonical arrangement of AC
factors at `f` under renaming (`Normalization.RenamingKeeps` with `GTheory.acCanon`), where the
construction's names are faithful and the arguments have normal-form instances
(`SolvedPre.renamed_normal`). -/
theorem SolvedPre.holdsB_irreducibleAC (h : SolvedPre registry X cert)
    (hfaith : OpenNamesFaithful registry X) {f : Sig.FunSym} {ps : List Sig.GTermPattern}
    (hc : Constraint.irreducibleAC (.func f ps) ∈ X)
    (hps : ∀ a ∈ ps, evalNormal registry.theory a = true)
    (hlaw : Normalization.RenamingKeeps registry.theory.normTerm registry.theory.acCanon f)
    {tv : Sig.TermValuation}
    (htv : ∀ m ∈ (GTermPattern.func f ps).metas, tv m = valuation registry X m)
    (w : List (StepD Sig)) (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.irreducibleAC (.func f ps)).holdsB registry w tv iv π = true := by
  have hE := h.noEquationFailure
  unfold equationFailure at hE
  rw [Option.map_eq_none_iff] at hE
  have hn := List.findSome?_eq_none_iff.mp hE _ (Ctx.mem_expand_of_mem hc rfl)
  simp only at hn
  split at hn
  · rename_i hok
    simp only [Constraint.holdsB, decide_eq_true_eq]
    exact h.renamed_normal hfaith (.inr hc) hps hlaw htv (beq_iff_eq.mp hok)
  · cases hn

end Realization

end Tamalean.Core.Refutation.SolvedForm
