module

public import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionSimulation
public import Tamalean.Metatheory.Proof.Checker.RedundancyCommutativeSound
public import Tamalean.Metatheory.Proof.Constraints.IrreducibleClashSound
public import Tamalean.Engine.Proof.Checker.TrivialDeconstruction
public import Tamalean.Engine.Proof.Checker.OnePart
public import Tamalean.Metatheory.Proof.Constraints.GroupSplitSound
public import Tamalean.Metatheory.Proof.Constraints.AtomDistinctSound
public import Tamalean.Metatheory.Theory.GroupsSound

/-!
# Normal deduction among a model's criteria

Normal deduction at a theory's symbols (`normalDeduction`, `RedundancyDeduction.lean`) as a
redundancy criterion of a model, for a registry with its requirements
(`NormalDeduction.Requirements`, which a theory supplies):

* **the criterion's place** (`NormalDeduction.step`): right after normal construction, which its
  elimination keeps (`NormalDeduction.eliminate_normalConstruction`), and before pairing;
* **the later eliminations keep it**: pairing's inserts `coerce`s, projections and constructions
  of transparent heads, which are steps outside the theory
  (`normalDeduction_pairingEliminate`); the merges remove steps (`normalDeduction.sublist`); and
  the elimination of deconstruction at the second argument of a commutative symbol changes no
  step at a theory symbol, since the theory admits none there
  (`normalDeduction_commutativeEliminate`);
* **the forbidden patterns**, each with its proof from the criterion, generic in the theory's
  tests on patterns (`NormalDeduction.PatternTests`):
  - `kdUnadmittedRule`: a step of a deconstruction rule of the theory that has no admitted
    instance;
  - `kdUnadmittedPremise`: a node of a deconstruction rule of the theory whose `KD` premise,
    after the context's definitions, has no admitted instance;
  - `kdTwice`: an edge from the conclusion of a deconstruction at the first argument of `g` into
    the `KD` premise of one at the first argument of `h`, where `h` does not follow `g` (Tamarin's
    `forbiddenEdge` for `d_exp` after `d_exp`);
  - `kuCancels`: a node of a construction rule of the theory whose arguments, after the
    context's definitions, are those of no normal application, or a step of one that logs a
    term no normal application of its symbol has as normal form (Tamarin's N1 for the
    instances of a construction rule);
  - `kdTrivial`: a node of a deconstruction rule of the theory, at a symbol where every admitted
    deconstruction rewrites its application (`Requirements.rewrites`), whose application, read
    after the context's definitions, is its own normal form in every instance (Tamarin's
    `ruvariant /= ru`);
  - `kdOnePart`: a node of the deconstruction rule at the operation or the inverse of a group the
    carrier records, where no deconstruction of a single atom is admitted
    (`Requirements.onePart`), whose received term is an atom in every instance;
  - and the theory's own (`PatternTests.more`), such as xor's `kdUnadmittedKey`;
* **the built-in criteria with it** (`Builtin.deductionCriteria`): normal construction, normal
  deduction, pairing, the merges, and deconstruction at the first argument of a commutative
  symbol, with the checker's evidence for them (`Builtin.deductionEvidence`: eager splitting and
  the merges) and its certificate (`Builtin.deductionEvidence_sound`).

Nothing here names a theory: Diffie–Hellman's instance is in
`Tamalean/Metatheory/Theories/DHGroup/NormalDeduction.lean`.

A pattern rejects only what the criterion excludes under every valuation that realizes the
context.  A pattern of a context stands for its instances' normal forms, and an application of a
theory symbol to open terms may normalize to anything, so the theory's tests on patterns decide
what they can and accept nothing else.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-! ## The later eliminations keep the criterion -/

section Compose

variable {D : TheoryDeduction Sig}

/-- A step of pairing's derivation is outside a theory whose symbols are not argument-wise: a
`coerce`, a projection, or a construction at a transparent head, which is argument-wise. -/
theorem DerivedStep.outsideTheory {heads : List (TransparentHead registry)}
    (hna : ∀ g, D.inT g = true → registry.theory.argwise g = false) {st : GStep Sig}
    (hd : DerivedStep registry heads st) : OutsideTheory D st := by
  cases hd with
  | coerce v _ _ => exact outsideTheory_of_coerce rfl
  | proj h _ i hi whole =>
      have hc : (projStep registry h i whole).lawfulRule.rule.conclusions =
          [.KD (.metaVar ⟨i⟩)] := by
        simp only [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some, (h.ok'.2.2.2.2.2 i hi).2.2.1]
      refine ⟨fun g _ hr => ?_, fun g k _ _ hr => ?_⟩
      · have := congrArg GProtocolRule.conclusions hr
        rw [hc] at this
        simp [AttackerRules.kuApplyRule] at this
      · have := congrArg GProtocolRule.conclusions hr
        rw [hc] at this
        simp [AttackerRules.kdTheoryRule] at this
  | construct h _ whole =>
      have hhr : (constructStep registry h whole).lawfulRule.rule =
          AttackerRules.kuApplyRule Sig h.f := h.ok'.2.2.2.2.1
      refine ⟨fun g hg hr => ?_, fun g k _ _ hr => ?_⟩
      · obtain rfl : g = h.f := kuApplyRule_inj (hr.symm.trans hhr)
        have := hna _ hg
        rw [h.ok'.2.1] at this
        cases this
      · exact absurd (hhr.symm.trans hr).symm kdTheoryRule_ne_kuApplyRule

/-- **Pairing's elimination keeps normal deduction**: it inserts `coerce`s, projections and
constructions of transparent heads, anywhere in the trace, and they are steps outside the
theory. -/
theorem normalDeduction_pairingEliminate (hr : NormalDeduction.Requirements registry)
    (heads : List (TransparentHead registry)) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (h : normalDeduction hr.deduction dt) :
    normalDeduction hr.deduction (pairingEliminate registry heads dt) := by
  have key : ∀ pre st, pre ++ [st] <+: dt → pairingBlock registry heads st = [st] ∨
      ∀ x ∈ pairingBlock registry heads st, OutsideTheory hr.deduction x := by
    intro pre st hp
    by_cases hk : transparentCoerce registry heads st = true
    · right
      simp only [pairingBlock, hk, ↓reduceIte]
      have hth : st.theory = registry.theory := by
        obtain ⟨_, hs⟩ := htr
        exact hs.step_theory st (hp.subset (by simp))
      have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
        simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
      exact fun x hx => (derivedStep_of_mem registry heads _ hnorm x hx).outsideTheory
        fun g hg => hr.normal.not_argwise hg
    · left
      simp [pairingBlock, hk]
  refine ⟨StepLocal.rewrite h.1 fun pre st hp st' hst' => ?_,
    PairwiseOrdered.rewrite h.2 fun pre st hp => ?_⟩
  · rcases key pre st hp with heq | hout
    · left
      rw [heq] at hst'
      exact List.mem_singleton.mp hst'
    · exact .inr (hout st' hst').normal
  · exact (key pre st hp).imp_right fun hout x hx y =>
      (hout x hx).follows hr.notFollows_spec y

/-- **The elimination of deconstruction at the second argument of a commutative symbol keeps
normal deduction**: the theory admits no deconstruction there, so a step the elimination
changes is at a symbol outside the theory, and so is what it becomes. -/
theorem normalDeduction_commutativeEliminate (hr : NormalDeduction.Requirements registry)
    (hc : CommutativeDeconstruction.Requirements registry) {dt : GDetailedTrace Sig}
    (h : normalDeduction hr.deduction dt) :
    normalDeduction hr.deduction (CommutativeDeconstruction.eliminate registry dt) := by
  refine normalDeduction_map hr.notFollows_spec (fun st hst => ?_) h
  rcases CommutativeDeconstruction.commuteStep_cases registry.theory.commutative st with
    ⟨f, hf, hd, hrule, heq⟩ | ⟨heq, -⟩
  · right
    rw [heq]
    have ha := hc.arity hf
    refine ⟨fun g _ hr' => absurd hr' kdTheoryRule_ne_kuApplyRule, fun g i hg _ hr' => ?_⟩
    obtain ⟨rfl, -⟩ := kdTheoryRule_inj (by omega : 0 < Sig.funArity f) hr'
    have hadm := (h.1 st hst).2 f 1 hg (by omega) hrule
    rw [hr.commutative f hf hg] at hadm
    cases hadm
  · exact .inl heq

end Compose

/-! ## The forbidden patterns -/

namespace NormalDeduction
open Tamalean.Engine.NormalDeduction

theorem constructionRule?_eq_some {inT : Sig.FunSym → Bool} {r : GProtocolRule Sig}
    {g : Sig.FunSym} (h : constructionRule? inT r = some g) :
    inT g = true ∧ r = AttackerRules.kuApplyRule Sig g := by
  unfold constructionRule? at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc
    · cases h
  · cases h

section Patterns

variable {D : TheoryDeduction Sig} (tests : PatternTests registry D)
  (Pre : GDetailedTrace Sig → Prop)

/-- **The forbidden pattern `kdUnadmittedRule`**: a context that names a step of a deconstruction
rule of the theory that has no admitted instance (`PatternTests.never`).  Every deconstruction
at a theory symbol is admitted on the traces the criterion keeps. -/
def unadmittedRule : ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt :=
  ForbiddenPattern.ofStep "kdUnadmittedRule" (unadmittedRuleShape D tests.never)
    fun hn st hst _ r _ _ hb hm => by
      unfold unadmittedRuleShape at hb
      split at hb
      · rename_i g i hd
        obtain ⟨hg, hi, hr⟩ := theoryDeconstruction?_eq_some hd
        have hadm := (hn.2.1 st hst).2 g i hg hi (hm.1 ▸ hr)
        rw [tests.never_sound hb] at hadm
        cases hadm
      · cases hb

/-- **The forbidden pattern `kdUnadmittedPremise`**: a context with a node of a deconstruction
rule of the theory whose `KD` premise, read after the context's definitions, has no admitted
instance (`PatternTests.unadmitted`).  A step that realizes the node reads `KD` of an instance
of that pattern, and is admitted on the traces the criterion keeps. -/
def unadmittedPremise : ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt :=
  ForbiddenPattern.ofNode "kdUnadmittedPremise" (unadmittedPremiseShape D tests.unadmitted)
    fun hv hn st hst tv res sorted n hres hsorted hb hrule hparams => by
      unfold unadmittedPremiseShape at hb
      split at hb
      · rename_i g i hd
        obtain ⟨hg, hi, hr⟩ := theoryDeconstruction?_eq_some hd
        have hth : st.theory = registry.theory := by
          obtain ⟨_, hs⟩ := hv.1
          exact hs.step_theory st hst
        have hadm := (hn.2.1 st hst).2 g i hg hi (hrule ▸ hr)
        have hx : (⟨i⟩ : TermMetaId) ∈ n.rule.rule.params := by
          rw [hr]
          simp only [AttackerRules.kdTheoryRule, List.mem_map, List.mem_range]
          exact ⟨i, hi, rfl⟩
        rw [hth, hparams _ hx, ← hres, tests.unadmitted_sound hsorted hb] at hadm
        cases hadm
      · cases hb

/-- **The forbidden pattern `kdTwice`**: a context with an edge from the conclusion of a
deconstruction at the first argument of `g` into the `KD` premise of one at the first argument of
`h`, where `h` does not follow `g`.  The edge's fact is the `KD` the earlier step concluded and
the later one reads, which the criterion excludes.  Tamarin's `forbiddenEdge` for two `d_exp` rules (`solveChain`,
`lib/theory/src/Theory/Constraint/Solver/Goals.hs`). -/
def twice (D : TheoryDeduction Sig) (hnf : ∀ p ∈ D.notFollows, 0 < Sig.funArity p.2) :
    ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt :=
  ForbiddenPattern.ofEdge "kdTwice" (twiceShape D)
    @fun dt hn k₁ k₂ h₁ h₂ hlt k l f hb hcf hpf => by
      simp only [twiceShape, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
        decide_eq_true_eq] at hb
      obtain ⟨⟨rfl, rfl⟩, p, hp, ha, hbr⟩ := hb
      refine List.pairwise_iff_getElem.mp hn.2.2 k₁ k₂ h₁ h₂ hlt p hp ha hbr ?_
      have hf : f = GFact.KD ((dt[k₂]).theory.normTerm ((dt[k₂]).valuation ⟨0⟩)) := by
        have := hpf
        simp only [GStep.premise?, hbr, AttackerRules.kdTheoryRule, List.getElem?_map,
          List.getElem?_range (hnf p hp), Option.map_some, ↓reduceIte, Option.some.injEq,
          evalT_KD] at this
        exact this.symm
      rw [← hf]
      exact GStep.mem_conclusion_iff.mpr ⟨0, hcf⟩

/-- **A construction whose arguments cancel**: a context with a node of a construction rule of
the theory whose arguments, read after the context's definitions, are those of no normal
application (`PatternTests.cancels`).  A step that realizes the node applies the symbol to
instances of those patterns, and every construction at a theory symbol is a normal application
on the traces the criterion keeps.  It reads the arguments of the node; the term the step logs
may be the normal form of another, normal application. -/
def cancellingArguments : ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt :=
  ForbiddenPattern.ofNode "kuCancels" (cancelsShape D tests.cancels)
    fun hv hn st hst tv res sorted n hres hsorted hb hrule hparams => by
      unfold cancelsShape at hb
      split at hb
      · rename_i g hd
        obtain ⟨hg, hr⟩ := constructionRule?_eq_some hd
        have hth : st.theory = registry.theory := by
          obtain ⟨_, hs⟩ := hv.1
          exact hs.step_theory st hst
        have hnorm := (hn.2.1 st hst).1 g hg (hrule ▸ hr)
        have hc := tests.cancels_sound (tv := tv) hsorted hb
        have heq : ((List.range (Sig.funArity g)).map fun k => res (n.σ ⟨k⟩)).map
            (fun p => registry.theory.normTerm (p.eval tv)) =
            (constructionArgs st.valuation g).map st.theory.normTerm := by
          rw [constructionArgs, List.map_map, List.map_map]
          refine List.map_congr_left fun k hk => ?_
          have hx : (⟨k⟩ : TermMetaId) ∈ n.rule.rule.params := by
            rw [hr]
            simp only [AttackerRules.kuApplyRule, List.mem_map, List.mem_range]
            exact ⟨k, List.mem_range.mp hk, rfl⟩
          simp only [Function.comp_apply]
          rw [hth, hparams _ hx, hres]
        rw [heq, hnorm] at hc
        cases hc
      · cases hb

/-- **A construction at `g` that concludes no application of `g`**: a context that names a step
of the construction rule of `g` and logs at its slot the `KU` of a term that no normal
application of `g` has as its normal form (`PatternTests.cancelsTo`), read after the context's
definitions, or of a term that one of its equations equates with such a term.  The step logs
the `KU` of the normal form of its application, which is normal on the traces the criterion
keeps. -/
def cancellingConclusion (g : Sig.FunSym) :
    ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt :=
  ForbiddenPattern.ofValid <| ForbiddenPattern.ofLoggedResolved "kuCancels"
    (constructionOf D.inT g) (tests.cancelsTo g)
    fun hn st hst tv sorted t hsorted hrule hbad hlog => by
      simp only [constructionOf, Bool.and_eq_true, decide_eq_true_eq] at hrule
      obtain ⟨hg, hr⟩ := hrule
      have hth : st.theory = registry.theory := by
        obtain ⟨_, hs⟩ := hn.1.1
        exact hs.step_theory st hst
      have hnorm := (hn.2.2.1 st hst).1 g hg hr
      rw [construction_mem_label hr, GAction.KU.injEq, hth] at hlog
      rw [hth] at hnorm
      refine tests.cancelsTo_sound hsorted hbad _ (by simp [constructionArgs])
        (fun a ha => ?_) hnorm ?_
      · obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
        exact registry.theory.normTerm_idempotent b
      · rw [hlog]
        exact registry.theory.normFunc_congr g _ _
          (by simp [registry.theory.normTerm_idempotent])

/-- **The forbidden pattern `kuCancels`**: a construction at a theory symbol that is no normal
application, read off its arguments (`cancellingArguments`) or off the term it concludes
(`cancellingConclusion`, for each symbol `syms` lists).  Tamarin's N1 for the instances of a
construction rule. -/
def cancelling (syms : List Sig.FunSym) :
    ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt :=
  ForbiddenPattern.any "kuCancels"
    (cancellingArguments tests Pre :: syms.map (cancellingConclusion tests Pre))

/-- **The forbidden pattern `kdTrivial`**: a context with a node of the deconstruction rule of a
theory symbol `g` at which every admitted deconstruction rewrites its application (`rewrites`,
`AdmitsRewritesAt`), whose application, read after the context's definitions, is normal at its
root in every instance (`trivialDeconstructionCheck`, `rootNormal_sound`).  A step that realizes
the node applies `g` to the normal forms of the node's parameters, which is then its own normal
form, so the theory admits the step nowhere. -/
def trivialDeconstruction (rewrites : Sig.FunSym → Bool)
    (hrw : ∀ g, rewrites g = true → AdmitsRewritesAt registry.theory D g) :
    ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt where
  name := "kdTrivial"
  check := trivialDeconstructionCheck registry.theory D.inT rewrites
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, hreal⟩ := hreal
    have hex := Ctx.expand_holds hreal
    have hres := resolveN_sound registry.theory tv (ctxDefs_sound registry hex)
      ((ctxDefs registry.theory ctx.expand).length + 1)
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | node j n =>
        obtain ⟨h, hrule, hparams⟩ := hreal _ hc
        suffices key : ∀ st ∈ dt, st.lawfulRule = n.rule →
            (∀ x ∈ n.rule.rule.params, registry.theory.normTerm (st.valuation x) =
              registry.theory.normTerm ((n.σ x).eval tv)) → False from
          key _ (List.getElem_mem h) hrule hparams
        intro st hst hrule hparams
        have hth : st.theory = registry.theory := by
          obtain ⟨_, hs⟩ := hv.1
          exact hs.step_theory _ hst
        simp only at hb
        split at hb
        · rename_i g _ hconc
          simp only [Bool.and_eq_true] at hb
          obtain ⟨⟨⟨hg, hrg⟩, hsome⟩, hroot⟩ := hb
          obtain ⟨⟨g', i⟩, hd⟩ := Option.isSome_iff_exists.mp hsome
          obtain ⟨-, hi, hr⟩ := theoryDeconstruction?_eq_some hd
          have hgg : g' = g := by
            rw [hr] at hconc
            simp only [AttackerRules.kdTheoryRule] at hconc
            injection hconc with hc1
            injection hc1 with hc2
            injection hc2 with hc3
          subst hgg
          have hadm := (hn.2.1 st hst).2 g' i hg hi (hrule ▸ hr)
          rw [hth] at hadm
          have hpar : ∀ k < Sig.funArity g', registry.theory.normTerm (st.valuation ⟨k⟩) =
              registry.theory.normTerm ((n.σ ⟨k⟩).eval tv) := fun k hk => by
            refine hparams _ ?_
            rw [hr]
            simp only [AttackerRules.kdTheoryRule, List.mem_map, List.mem_range]
            exact ⟨k, hk, rfl⟩
          change rootNormal registry.theory (closeUnderDefs (ctxDefs registry.theory ctx.expand)
              ((ctxDefs registry.theory ctx.expand).length + 1) (atomMetas ctx.expand))
              ((irreducibleApps ctx.expand).map (resolveN (ctxDefs registry.theory ctx.expand)
                ((ctxDefs registry.theory ctx.expand).length + 1)))
              (trivialApplication (ctxDefs registry.theory ctx.expand) g' n) = true at hroot
          have hnf := rootNormal_sound registry hex hroot
          refine hrw g' hrg hg i _ _ ?_ hadm ?_
          · intro a ha
            rw [keys_put_back (fun k => registry.theory.normTerm (st.valuation ⟨k⟩)) hi] at ha
            obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
            exact registry.theory.normTerm_idempotent _
          · rw [keys_put_back (fun k => registry.theory.normTerm (st.valuation ⟨k⟩)) hi]
            have hargs : ((List.range (Sig.funArity g')).map fun k =>
                resolveN (ctxDefs registry.theory ctx.expand)
                  ((ctxDefs registry.theory ctx.expand).length + 1) (n.σ ⟨k⟩)).map
                  (fun b => registry.theory.normTerm (b.eval tv)) =
                (List.range (Sig.funArity g')).map fun k =>
                  registry.theory.normTerm (st.valuation ⟨k⟩) := by
              rw [List.map_map]
              refine List.map_congr_left fun k hk => ?_
              simp only [Function.comp_apply]
              rw [hres, hpar k (List.mem_range.mp hk)]
            rw [hargs, GTermPattern.eval_func] at hnf
            rw [← hnf]
            exact registry.theory.normTerm_idempotent _
        · cases hb
    | _ => simp at hb

/-- The normal form of an instance of a pattern `DegreeAtom` accepts is an atom of the group. -/
theorem groupAtomT_of_degreeAtom {T : GTheory Sig} {G : SymbolGroup Sig.toGTermSignature}
    {tv : Sig.TermValuation} {p : Sig.GTermPattern} (h : DegreeAtom T G tv p) :
    GroupAtomT G (T.normTerm (p.eval tv)) := by
  cases p with
  | func f args =>
      simp only [DegreeAtom] at h
      obtain ⟨h₁, h₂, h₃, h₄, bs, hbs⟩ := h
      rw [hbs]
      exact ⟨h₁, h₂, h₃, h₄⟩
  | fresh _ | const _ | metaVar _ =>
      simp only [DegreeAtom] at h
      rcases h with h | h <;>
      · revert h
        cases T.normTerm (GTerm.eval _ tv) <;> simp [GroupAtomT, GTerm.IsFresh, GTerm.IsConst]

/-- An application `keptAtom` accepts is an atom of the group in every instance: the carrier
keeps its head. -/
theorem keptAtom_degreeAtom {T : GTheory Sig} {G : SymbolGroup Sig.toGTermSignature}
    {tv : Sig.TermValuation} :
    ∀ {p : Sig.GTermPattern}, keptAtom T G p = true → DegreeAtom T G tv p
  | .func f args, h => by
      simp only [keptAtom, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, ne_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, hk⟩, hl⟩ := h
      refine ⟨h₁, fun e => h₂ e, h₃, h₄, ?_⟩
      rw [GTermPattern.eval_func]
      exact T.keepsHead_sound f hk _ (by simp [hl])
  | .metaVar _, h | .fresh _, h | .const _, h => by simp [keptAtom] at h

/-- **The forbidden pattern `kdOnePart`**: a context with a node of the deconstruction rule at the
first argument of the operation or of the inverse of a group `G` the carrier records, at which no
deconstruction of a single atom is admitted (`onePart`, `OnePartAt`), whose received term is an atom
in every instance (`onePartCheck`).  A step that realizes the node reads that atom's normal form,
which the theory admits nowhere. -/
def onePartPattern (onePart : SymbolGroup Sig.toGTermSignature → Bool)
    (hk : ∀ G, onePart G = true → OnePartAt registry.theory D G) :
    ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt where
  name := "kdOnePart"
  check := onePartCheck registry.theory D.inT onePart
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, hreal⟩ := hreal
    have hex := Ctx.expand_holds hreal
    have hres := resolveN_sound registry.theory tv (ctxDefs_sound registry hex)
      ((ctxDefs registry.theory ctx.expand).length + 1)
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | node j n =>
        obtain ⟨h, hrule, hparams⟩ := hreal _ hc
        suffices key : ∀ st ∈ dt, st.lawfulRule = n.rule →
            (∀ x ∈ n.rule.rule.params, registry.theory.normTerm (st.valuation x) =
              registry.theory.normTerm ((n.σ x).eval tv)) → False from
          key _ (List.getElem_mem h) hrule hparams
        intro st hst hrule hparams
        have hth : st.theory = registry.theory := by
          obtain ⟨_, hs⟩ := hv.1
          exact hs.step_theory _ hst
        simp only at hb
        split at hb
        · rename_i g _ _
          simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq,
            Bool.or_eq_true] at hb
          obtain ⟨hg, G, -, ⟨⟨hGg, hsel⟩, hd⟩, hatom⟩ := hb
          simp only [Thunk.get] at hatom
          obtain ⟨-, hi, hr⟩ := theoryDeconstruction?_eq_some hd
          have hadm := (hn.2.1 st hst).2 g 0 hg hi (hrule ▸ hr)
          rw [hth] at hadm
          have h0 : registry.theory.normTerm (st.valuation ⟨0⟩) =
              registry.theory.normTerm ((resolveN (ctxDefs registry.theory ctx.expand)
                ((ctxDefs registry.theory ctx.expand).length + 1) (n.σ ⟨0⟩)).eval tv) := by
            rw [hres]
            refine hparams _ ?_
            rw [hr]
            simp only [AttackerRules.kdTheoryRule, List.mem_map, List.mem_range]
            exact ⟨0, hi, rfl⟩
          have hdt : DegreeAtom registry.theory G tv (resolveN (ctxDefs registry.theory ctx.expand)
              ((ctxDefs registry.theory ctx.expand).length + 1) (n.σ ⟨0⟩)) := by
            rcases hatom with ha | ha
            · exact groupAtom_degreeAtom registry hex G _ ha
            · exact keptAtom_degreeAtom ha
          rw [h0] at hadm
          rw [(hk G hsel).never g (hGg.imp Eq.symm id) _ _ (registry.theory.normTerm_idempotent _)
            (groupAtomT_of_degreeAtom hdt)] at hadm
          cases hadm
        · cases hb
    | _ => simp at hb

end Patterns

/-! ## The package -/

/-- **Normal deduction as a redundancy criterion**, for a registry that passes its requirements,
on top of normal construction for the theory's symbols, which its elimination keeps: the
elimination's result meets the criterion, which implies normal construction's.  Its forbidden
patterns are `kdUnadmittedRule`, `kdUnadmittedPremise`, `kdTwice`, `kuCancels`, the theory's own,
and `kdTrivial` where some symbol has `Requirements.rewrites`, last, so that the patterns of a
theory without it keep their places. -/
def step (hr : Requirements registry) :
    RedundancyStep registry
      (RedundancyCriteria.none.extend (normalConstruction registry hr.normal)).NonRedundant where
  criterion := normalDeduction hr.deduction
  eliminate := RedundancyStep.Pass.exists
    { eliminate := eliminate hr
      valid _ hv _ := eliminate_valid hr hv
      establishes _ hv _ := eliminate_criterion hr hv.1
      preserves _ hv _ := ⟨trivial, eliminate_normalConstruction hr hv.1⟩
      labels _ hv _ := kuFreeLabels_eliminate hr hv.1 }
  patterns := [unadmittedRule hr.patterns _, unadmittedPremise hr.patterns _,
    twice _ hr.deduction fun p hp => (hr.notFollows_spec p hp).2.2,
    cancelling hr.patterns _ (Sig.funSymbols.filter hr.deduction.inT)] ++
    hr.patterns.more.map (·.weaken fun _ h => h.2.1) ++
    (if Sig.funSymbols.any hr.rewrites then [trivialDeconstruction _ hr.rewrites hr.rewrites_sound]
    else []) ++
    if registry.theory.groups.any hr.onePart then [onePartPattern _ hr.onePart hr.onePart_sound]
    else []

end NormalDeduction

/-! ## The built-in criteria with normal deduction -/

/-- **The built-in redundancy criteria of a model whose theory has normal deduction**: normal
construction, normal deduction, pairing for the transparent heads `heads`, the merges of `KU`
facts and of `KD` facts, and deconstruction at the first argument of a commutative symbol, for a
registry that passes the requirements of normal deduction (`hr`) and of the last (`hc`).  A
model over Diffie–Hellman whose rules pass the multiplication restriction has them.  Each
elimination keeps the criteria before it: pairing's and the commutative one's keep normal
deduction (`normalDeduction_pairingEliminate`, `normalDeduction_commutativeEliminate`), and the
merges remove steps.  Fresh names need every deconstruction to conclude a subterm of its `KD`
premise, which a theory with normal deduction has not (`d_exp`); deconstruction before
construction comes on top of these criteria, with another elimination
(`Builtin.deductionOrderCriteria`, `RedundancyDeductionOrder.lean`). -/
def Builtin.deductionCriteria (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (hr : NormalDeduction.Requirements registry)
    (hc : CommutativeDeconstruction.Requirements registry) : RedundancyCriteria registry :=
  (((((RedundancyCriteria.none.extend (normalConstruction registry hr.normal)).extend
      (NormalDeduction.step hr)).extend
      (pairingStep registry heads _ fun _ hv h =>
        ⟨⟨trivial, normalConstructionCriterion_pairingEliminate hr.normal.inT heads hv.1 h.1.2⟩,
          normalDeduction_pairingEliminate hr heads hv.1 h.2⟩)).extend
      (kuMerges registry fun hs h =>
        ⟨⟨⟨trivial, StepLocal.sublist h.1.1.2 hs⟩, h.1.2.sublist hs⟩, StepLocal.sublist h.2 hs⟩)).extend
      (kdMerges registry fun hs h =>
        ⟨⟨⟨⟨trivial, StepLocal.sublist h.1.1.1.2 hs⟩, h.1.1.2.sublist hs⟩,
          StepLocal.sublist h.1.2 hs⟩, MergedBy.sublist h.2 hs⟩)).extend
    (CommutativeDeconstruction.step hc _ fun _ hv h =>
      have hf := CommutativeDeconstruction.eliminate_facts hc hv.1
      have hku := keepsKU_of_map hf fun st _ => CommutativeDeconstruction.commuteStep_eq_or st
      ⟨⟨⟨⟨⟨trivial, normalConstructionCriterion_map hku h.1.1.1.1.2⟩,
            normalDeduction_commutativeEliminate hr hc h.1.1.1.2⟩,
          pairingCriterion_map hku h.1.1.2⟩,
        ConclusionOnly.map (MergedBy.conclusionOnly _) hf h.1.2⟩,
        ConclusionOnly.map (MergedBy.conclusionOnly _) hf h.2⟩)

section Deduction

variable {heads : List (TransparentHead registry)} {hr : NormalDeduction.Requirements registry}
  {hc : CommutativeDeconstruction.Requirements registry} {dt : GDetailedTrace Sig}

/-- The traces the built-in criteria with normal deduction keep: no construction at a symbol of
the theory concludes a layer atom, normal deduction, no pair is coerced, the merges, and no step
of the deconstruction rule at the second argument of a commutative symbol. -/
theorem Builtin.nonRedundant_iff_deduction :
    (Builtin.deductionCriteria registry heads hr hc).NonRedundant dt ↔
      normalConstructionCriterion hr.normal.inT dt ∧ normalDeduction hr.deduction dt ∧
        pairingCriterion registry heads dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
          CommutativeDeconstruction.criterion registry dt :=
  ⟨fun h => ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩,
    fun h => ⟨⟨⟨⟨⟨⟨trivial, h.1⟩, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩⟩

end Deduction

/-- **A construction at `g` is `canon` of itself** on the traces that meet normal deduction, where
the theory sends each normal application at `g` to `canon` of it (`hs`): the step's construction
is a normal application (`NormalApplication`). -/
private theorem NormalDeduction.Requirements.construction_canon
    (hr : NormalDeduction.Requirements registry) {NR : GDetailedTrace Sig → Prop}
    (hND : ∀ dt, registry.ValidTrace dt → NR dt → normalDeduction hr.deduction dt)
    {g : Sig.FunSym} (canon : Sig.GTerm → Sig.GTerm)
    (hs : hr.deduction.inT g = true ∧ ∀ args : List Sig.GTerm, args.length = Sig.funArity g →
      (∀ a ∈ args, registry.theory.normTerm a = a) → hr.deduction.normalApp g args = true →
        registry.theory.normTerm (.func g args) = canon (.func g args)) :
    ∀ dt, registry.ValidTrace dt → NR dt → ∀ (i : Nat) (hi : i < dt.length),
      (dt[i]'hi).lawfulRule.rule = AttackerRules.kuApplyRule Sig g →
        registry.theory.normTerm (.func g ((List.range (Sig.funArity g)).map fun k =>
            registry.theory.normTerm ((dt[i]'hi).valuation ⟨k⟩))) =
          canon (.func g ((List.range (Sig.funArity g)).map fun k =>
            registry.theory.normTerm ((dt[i]'hi).valuation ⟨k⟩))) := by
  intro dt hv hn i hi hrule
  have hst : dt[i]'hi ∈ dt := List.getElem_mem hi
  have hth : (dt[i]'hi).theory = registry.theory := by
    obtain ⟨_, hs⟩ := hv.1
    exact hs.step_theory _ hst
  obtain ⟨hinT, hlaw⟩ := hs
  have hnorm := ((hND dt hv hn).1 _ hst).1 g hinT hrule
  rw [hth] at hnorm
  have h := hlaw ((constructionArgs (dt[i]'hi).valuation g).map registry.theory.normTerm)
    (by simp [constructionArgs])
    (fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact registry.theory.normTerm_idempotent b) hnorm
  simpa [constructionArgs, List.map_map, Function.comp_def] using h

/-- **A construction at a symbol of `irreducibleAt` is its own normal form** on the traces that
meet normal deduction: the theory's normal applications at that symbol are irreducible
(`NormalDeduction.Requirements.irreducibleAt_sound`).  The certificate the checker's
`Reduction.constructionNormal` takes (`ConstructionIrreducible`). -/
theorem NormalDeduction.Requirements.constructionIrreducible
    (hr : NormalDeduction.Requirements registry) {NR : GDetailedTrace Sig → Prop}
    (hND : ∀ dt, registry.ValidTrace dt → NR dt → normalDeduction hr.deduction dt)
    {g : Sig.FunSym} (hg : g ∈ hr.irreducibleAt) :
    Refutation.Checker.ConstructionIrreducible registry NR g :=
  hr.construction_canon hND (fun t => t) (hr.irreducibleAt_sound g hg)

/-- **A construction at a symbol of `irreducibleACAt` is its own normal form up to the
arrangement of AC factors** on the traces that meet normal deduction: the theory's normal
applications at that symbol have their canonical arrangement for their normal form
(`NormalDeduction.Requirements.irreducibleACAt_sound`).  The certificate the checker's
`Reduction.constructionNormal` takes at such a symbol (`ConstructionIrreducibleAC`). -/
theorem NormalDeduction.Requirements.constructionIrreducibleAC
    (hr : NormalDeduction.Requirements registry) {NR : GDetailedTrace Sig → Prop}
    (hND : ∀ dt, registry.ValidTrace dt → NR dt → normalDeduction hr.deduction dt)
    {g : Sig.FunSym} (hg : g ∈ hr.irreducibleACAt) :
    Refutation.Checker.ConstructionIrreducibleAC registry NR g :=
  hr.construction_canon hND registry.theory.acCanon (hr.irreducibleACAt_sound g hg)

/-- **The checker's evidence for the built-in criteria with normal deduction**, with
`MergeFacts`: eager splitting of every transparent head (`Reduction.kuImplicit`), the merges
(`Reduction.kuUnique`, `Reduction.kdUnique`), and the normal-form condition on the construction
nodes of the symbols the theory names (`Reduction.constructionNormal`,
`NormalDeduction.Requirements.irreducibleAt`), strict or up to the arrangement of AC factors
(`NormalDeduction.Requirements.irreducibleACAt`).  It is data; its certificate is
`Builtin.deductionEvidence_sound`. -/
@[instance_reducible]
def Builtin.deductionEvidence (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (_hm : MergeFacts registry)
    (hr : NormalDeduction.Requirements registry)
    (hc : CommutativeDeconstruction.Requirements registry) :
    Refutation.Checker.ReductionEvidence (Builtin.deductionCriteria registry heads hr hc) where
  transparent := heads.map fun h => (h.f, h.arity)
  kuUnique := true
  kdUnique := true
  constructionNormal := hr.irreducibleAt
  constructionNormalAC := hr.irreducibleACAt

/-- **The certificate of `Builtin.deductionEvidence`**: on the traces the criteria keep, a
construction at a symbol of the theory concludes no pair, so eager splitting is sound
(`transparentSplit_normal`), the merges hold, a construction at a symbol of `irreducibleAt` is its
own normal form (`NormalDeduction.Requirements.constructionIrreducible`), and one at a symbol of
`irreducibleACAt` is so up to the arrangement of AC factors
(`NormalDeduction.Requirements.constructionIrreducibleAC`). -/
theorem Builtin.deductionEvidence_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (hm : MergeFacts registry)
    (hr : NormalDeduction.Requirements registry)
    (hc : CommutativeDeconstruction.Requirements registry) :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _
      (Builtin.deductionCriteria registry heads hr hc)
      (Builtin.deductionEvidence registry heads hm hr hc) := by
  refine @Refutation.Checker.ReductionEvidenceSound.mk Sig _ registry _ _
    (Builtin.deductionEvidence registry heads hm hr hc) (fun p hp => ?_)
    (fun _ _ hv hn _ _ hi hj _ hli hlj => kuLogged_unique hm.ku hv.1 hn.1.1.2 hi hj hli hlj)
    (fun _ _ hv hn _ _ hi hj _ hci hcj => kdConcluded_unique hm.kd hv.1 hn.1.2 hi hj hci hcj)
    (fun hk => absurd hk Bool.false_ne_true) (fun _ hu => nomatch hu) (fun _ hG => nomatch hG)
    (fun _ hg => hr.constructionIrreducible
      (fun _ _ hn => (Builtin.nonRedundant_iff_deduction.mp hn).2.1) hg)
    (fun _ hg => hr.constructionIrreducibleAC
      (fun _ _ hn => (Builtin.nonRedundant_iff_deduction.mp hn).2.1) hg)
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
  exact transparentSplit_normal hr.normal (fun _ h => h.1.1.1.2) (fun _ h => h.1.1.1.1.1.2) hh

end Tamalean.Metatheory
