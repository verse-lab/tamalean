module

public import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionOrder
public import Tamalean.Metatheory.Proof.Checker.ProductSplit
import Tamalean.Metatheory.Proof.Invariants.KnowledgeAtom

/-!
# The product split: the redundancy elimination

The product split (`GroupSplit.criterion`, `ProductSplit.lean`) asks that a step logging `KU` of
a product or an inverse come after steps logging `KU` of each atom the split reads off it.  This
file has its elimination, on the traces the built-in criteria before it keep (normal deduction,
pairing, the merges, the commutative criterion, deconstruction before construction with fresh
names), and shows that its result meets them all, and the split.

**What a theory supplies** (`SplitClosure`): its groups, each with what the criterion needs of it
(`GroupSplit.Group`), and a block of steps that makes `KU v` known from `KD v`, for a `v` headed
by one of them, with the atoms the split reads off each product first (`SplitClosure.spec`).
Under Diffie–Hellman the block reads the factor invariant: the atoms of a product the attacker
has deconstructed are known before, up to inverse (`FactorInvariant.lean`).  A theory without a
group supplies none (`SplitClosure.empty`), and then the split holds of every trace.

**The elimination** (`SplitClosure.eliminate`) is a pass like the first pass of deconstruction
before construction, followed by that criterion's second pass:

* the first pass (`SplitClosure.simulate`) walks the trace and builds a new run.  A step that
  coerces a product or an inverse is answered by the theory's block, which ends with `KU` of the
  term, and the step itself, which then derives what the run has and is left out (`appendNew`);
  every other step is answered by itself, left out where it derives what the run has.  The run
  keeps what the run of deconstruction before construction keeps (`Kept`: normal deduction,
  pairing, the commutative criterion, no `KD` after its `KU`, fresh names), derives nothing twice
  (`DerivedOnce`), meets the split, and has the original's labels apart from `KU` actions.  The
  `KU` a block adds is of a term the run has as `KD` or of one without a fresh name; so a later
  step of the trace that concludes `KD` of it derives what the run has, or would break the
  criteria the trace meets, and the run keeps no `KD` after its `KU` (`simulate_spec`);
* the second pass (`DeconstructionFirst.coerceKnown`) turns a construction of a term the run
  deconstructed before into a `coerce`, keeping every conclusion and label, so the split too.

The construction rules keep the split by themselves (`GroupSplit.need_of_step`), so only a
`coerce` of a product needs the block.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
  Tamalean.Engine.StandardRegistry
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff kuConcludedIn_iff kdConcludedIn_iff)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace DeductionOrder

/-! ## Appending without what is derived twice -/

section Append

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **What a block concludes, the run it is appended to without what it derives twice
concludes.** -/
theorem concluded_appendNew {acc : GDetailedTrace Sig} :
    ∀ (blk : GDetailedTrace Sig) {f : GFact Sig}, (∃ a ∈ acc ++ blk, f ∈ a.conclusion) →
      ∃ a ∈ appendNew acc blk, f ∈ a.conclusion := by
  intro blk
  induction blk using List.reverseRecOn with
  | nil => intro f h; simpa using h
  | append_singleton blk b ih =>
      intro f ⟨a, ha, hf⟩
      rw [appendNew_snoc]
      rw [← List.append_assoc] at ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨a', ha', hf'⟩ := ih ⟨a, ha, hf⟩
        split
        · exact ⟨a', ha', hf'⟩
        · exact ⟨a', List.mem_append_left _ ha', hf'⟩
      · rw [List.mem_singleton] at ha
        subst ha
        split
        · rename_i hr
          obtain ⟨f', -, ⟨-, hall, -⟩, a', ha', hf'⟩ := of_rederives hr
          rw [hall f hf]
          exact ⟨a', ha', hf'⟩
        · exact ⟨a, List.mem_append_right _ (List.mem_singleton_self _), hf⟩

/-- A step of a split registry that concludes `KU x` logs it. -/
theorem logged_of_concluded {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    {ps : List (GLawfulProtocolRule Sig)} {thys : List Sig.FunSym}
    (hs : ProtocolSplit registry axioms ps thys) {a : GStep Sig}
    (hmem : a.lawfulRule ∈ registry.rules) {x : Sig.GTerm} (hc : GFact.KU x ∈ a.conclusion) :
    GAction.KU x ∈ a.label := by
  obtain ⟨p, hC, hA⟩ := ku_step_shape hs hmem hc
  exact ku_label_of_conclusion hC hA hc

/-- **A logged `KU` of a block is logged by the run it is appended to without what it derives
twice.** -/
theorem logged_appendNew {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    {ps : List (GLawfulProtocolRule Sig)} {thys : List Sig.FunSym}
    (hs : ProtocolSplit registry axioms ps thys) {acc blk : GDetailedTrace Sig}
    (hmem : ∀ st ∈ acc ++ blk, st.lawfulRule ∈ registry.rules) {x : Sig.GTerm}
    (h : ∃ a ∈ acc ++ blk, GAction.KU x ∈ a.label) :
    ∃ a ∈ appendNew acc blk, GAction.KU x ∈ a.label := by
  obtain ⟨a, ha, hl⟩ := h
  obtain ⟨a', ha', hc⟩ := concluded_appendNew blk ⟨a, ha, ku_label_conclusion hs (hmem a ha) hl⟩
  exact ⟨a', ha', logged_of_concluded hs (hmem a' ((appendNew_sublist acc blk).subset ha')) hc⟩

/-- **The split survives leaving out what is derived twice.** -/
theorem criterion_appendNew {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    {ps : List (GLawfulProtocolRule Sig)} {thys : List Sig.FunSym}
    (hs : ProtocolSplit registry axioms ps thys) {groups : List (SymbolGroup Sig.toGTermSignature)}
    {acc : GDetailedTrace Sig} :
    ∀ (blk : GDetailedTrace Sig), (∀ st ∈ acc ++ blk, st.lawfulRule ∈ registry.rules) →
      GroupSplit.criterion groups (acc ++ blk) →
      GroupSplit.criterion groups (appendNew acc blk) := by
  intro blk
  induction blk using List.reverseRecOn with
  | nil => intro _ h; simpa using h
  | append_singleton blk b ih =>
      intro hmem h G hG
      rw [← List.append_assoc] at hmem h
      have hmem' : ∀ st ∈ acc ++ blk, st.lawfulRule ∈ registry.rules :=
        fun st hst => hmem st (List.mem_append_left _ hst)
      have h' := ih hmem' (fun G hG => (h G hG).of_append_left) G hG
      rw [appendNew_snoc]
      split
      · exact h'
      · exact h'.snoc fun e he => logged_appendNew hs hmem' ((h G hG).last e he)

end Append

/-! ## A block of the split -/

section Grow

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : TheoryDeduction Sig}
  {heads : List (TransparentHead registry)} {groups : List (SymbolGroup Sig.toGTermSignature)}

/-- **What a block of the split does**, after the run `cur`, from `t` to `t'`: it extends the run
as deconstruction before construction with fresh names asks (`Grows`), keeps the split, and adds
`KU` only of terms the run then has as `KD`, or that have no fresh name.  What a theory's block
proves (`SplitClosure.spec`, by `SplitGrows.spec`). -/
structure SplitGrows (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : TheoryDeduction Sig)
    (heads : List (TransparentHead registry)) (groups : List (SymbolGroup Sig.toGTermSignature))
    (cur : GDetailedTrace Sig) (t : GState Sig) (blk : GDetailedTrace Sig) (t' : GState Sig) :
    Prop where
  grows : Grows registry D heads true cur t blk t'
  split : GroupSplit.criterion groups (cur ++ blk)
  kuFrom : ∀ x, GFact.KU x ∈ t'.persistent →
    GFact.KU x ∈ t.persistent ∨ GFact.KD x ∈ t'.persistent ∨ x.freshFree = true

namespace SplitGrows

theorem refl {cur : GDetailedTrace Sig} (hk : Kept registry D heads true cur)
    (hc : GroupSplit.criterion groups cur) (t : GState Sig) :
    SplitGrows registry D heads groups cur t [] t :=
  ⟨Grows.refl hk t, by simpa using hc, fun _ h => .inl h⟩

theorem trans {cur b₁ b₂ : GDetailedTrace Sig} {t t₁ t₂ : GState Sig}
    (h₁ : SplitGrows registry D heads groups cur t b₁ t₁)
    (h₂ : SplitGrows registry D heads groups (cur ++ b₁) t₁ b₂ t₂) :
    SplitGrows registry D heads groups cur t (b₁ ++ b₂) t₂ := by
  refine ⟨h₁.grows.trans h₂.grows, by simpa [List.append_assoc] using h₂.split, fun x hx => ?_⟩
  rcases h₂.kuFrom x hx with h | h | h
  · rcases h₁.kuFrom x h with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl (h₂.grows.le.2 h'))
    · exact .inr (.inr h')
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- The theory's specification, from what its block does. -/
theorem spec {cur blk : GDetailedTrace Sig} {t t' : GState Sig}
    (h : SplitGrows registry D heads groups cur t blk t') :
    Grows registry D heads true cur t blk t' ∧ GroupSplit.criterion groups (cur ++ blk) ∧
      ∀ x, GFact.KU x ∈ t'.persistent →
        GFact.KU x ∈ t.persistent ∨ GFact.KD x ∈ t'.persistent ∨ x.freshFree = true :=
  ⟨h.grows, h.split, h.kuFrom⟩

end SplitGrows

/-- **What a run adds as `KU`**: a `KU` after it was there before, or some step of it concluded
it; so where each step's `KU` conclusions are of terms the run ends with as `KD`, or of terms
without a fresh name, so are those it adds. -/
theorem kuFrom_of_run' {blk : GDetailedTrace Sig} {t t' : GState Sig}
    (hrun : GSteps registry t blk t') {P : Sig.GTerm → Prop}
    (h : ∀ st ∈ blk, ∀ x, GFact.KU x ∈ st.conclusion → P x) :
    ∀ x, GFact.KU x ∈ t'.persistent → GFact.KU x ∈ t.persistent ∨ P x := by
  induction hrun with
  | refl => exact fun _ hx => .inl hx
  | @ext s₁ s₂ blk st hpre hlast ih =>
      intro x hx
      rcases hlast.persistent_origin hx with h₁ | h₁
      · exact ih (fun b hb y hy => h b (List.mem_append_left _ hb) y hy) x h₁
      · exact .inr (h st (List.mem_append_right _ (List.mem_singleton_self _)) x h₁)

theorem kuFrom_of_run {blk : GDetailedTrace Sig} {t t' : GState Sig}
    (hrun : GSteps registry t blk t')
    (h : ∀ st ∈ blk, ∀ x, GFact.KU x ∈ st.conclusion →
      GFact.KD x ∈ t'.persistent ∨ x.freshFree = true) :
    ∀ x, GFact.KU x ∈ t'.persistent →
      GFact.KU x ∈ t.persistent ∨ GFact.KD x ∈ t'.persistent ∨ x.freshFree = true :=
  kuFrom_of_run' hrun h

variable (hr : NormalDeduction.Requirements registry)
  (hG : ∀ G ∈ groups, GroupSplit.Group registry hr.deduction G)
include hr hG

/-- **A run that coerces no product keeps the split**: each of its steps does
(`GroupSplit.need_of_step`). -/
theorem split_of_run {cur blk : GDetailedTrace Sig} {t t' : GState Sig}
    (hcur : GSteps registry initialState cur t) (hrun : GSteps registry t blk t')
    (hnd : normalDeduction hr.deduction (cur ++ blk))
    (hno : ∀ st ∈ blk, st.lawfulRule = AttackerRules.coerce Sig → ∀ G ∈ groups,
      G.headedT (st.theory.normTerm (st.valuation ⟨0⟩)) = false)
    (hc : GroupSplit.criterion groups cur) : GroupSplit.criterion groups (cur ++ blk) := by
  induction hrun with
  | refl => simpa using hc
  | @ext s₁ s₂ blk st hpre hlast ih =>
      have hsub : List.Sublist (cur ++ blk) (cur ++ (blk ++ [st])) := by
        rw [← List.append_assoc]; exact List.sublist_append_left _ _
      have ih' := ih (hnd.sublist hsub)
        (fun b hb => hno b (List.mem_append_left _ hb))
      intro G hGm
      rw [← List.append_assoc]
      exact (ih' G hGm).snoc (GroupSplit.need_of_step hr (hG G hGm) (hcur.append hpre) hlast
        (ih' G hGm) (hnd.1 st (by simp)).1
        (fun hco => hno st (by simp) hco G hGm))

/-- **A block that grows the run, coerces no product, and concludes `KU` only of terms the run
then has as `KD` or without a fresh name, is a block of the split.** -/
theorem SplitGrows.of_grows {cur blk : GDetailedTrace Sig} {t t' : GState Sig}
    (hcur : GSteps registry initialState cur t)
    (g : Grows registry hr.deduction heads true cur t blk t')
    (hno : ∀ st ∈ blk, st.lawfulRule = AttackerRules.coerce Sig → ∀ G ∈ groups,
      G.headedT (st.theory.normTerm (st.valuation ⟨0⟩)) = false)
    (hku : ∀ st ∈ blk, ∀ x, GFact.KU x ∈ st.conclusion →
      GFact.KD x ∈ t'.persistent ∨ x.freshFree = true)
    (hc : GroupSplit.criterion groups cur) :
    SplitGrows registry hr.deduction heads groups cur t blk t' :=
  ⟨g, split_of_run hr hG hcur g.run g.kept.deduction hno hc, kuFrom_of_run g.run hku⟩

omit hG in
/-- **The `coerce` of a product after its atoms** is a block of the split: what the split reads
off the product the run has as `KU`. -/
theorem SplitGrows.coerce {cur : GDetailedTrace Sig} {t t' : GState Sig} {v : Sig.GTerm}
    (hcur : GSteps registry initialState cur t)
    (g : Grows registry hr.deduction heads true cur t [coerceStep registry v] t')
    (hv : registry.theory.normTerm v = v) (hKD : GFact.KD v ∈ t.persistent)
    (hatoms : ∀ G ∈ groups, ∀ e ∈ G.splitAtoms v, GFact.KU e ∈ t.persistent)
    (hc : GroupSplit.criterion groups cur) :
    SplitGrows registry hr.deduction heads groups cur t [coerceStep registry v] t' := by
  have hco : (coerceStep registry v).lawfulRule = AttackerRules.coerce Sig := rfl
  have hterm : coerceTerm (coerceStep registry v) = v := by
    simp [coerceTerm, coerceStep, hv]
  refine ⟨g, fun G hGm => (hc G hGm).snoc fun e ⟨u, hu, he⟩ => ?_, fun x hx => ?_⟩
  · have hc' := (coerce_label_isKU hco)
    have hu' : GFact.KU u ∈ (coerceStep registry v).conclusion := by
      obtain ⟨axioms, ps, thys, hs⟩ := hr.split
      exact ku_label_conclusion hs (by
        simpa [coerceStep] using hr.normal.coerce_mem) hu
    rw [coerce_mem_conclusion hco, GFact.KU.injEq, hterm] at hu'
    subst hu'
    exact GroupSplit.logged_of_mem hr hcur (hatoms G hGm e he)
  · refine kuFrom_of_run g.run (fun st hst y hy => ?_) x hx
    rw [List.mem_singleton.mp hst, coerce_mem_conclusion hco, GFact.KU.injEq, hterm] at hy
    subst hy
    exact .inl (g.le.2 hKD)

end Grow

/-! ## The first pass -/

section Pass

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : TheoryDeduction Sig}
  {heads : List (TransparentHead registry)} (S : SplitClosure registry D heads)

/-- **The step coerces a term headed by one of the split's groups.** -/
@[expose] def SplitClosure.coercesProduct (st : GStep Sig) : Bool :=
  decide (st.lawfulRule = AttackerRules.coerce Sig) && S.groups.any fun G => G.headedT (coerceTerm st)

/-- **What answers a step of the original trace**, from the new run `acc` built so far: for a
`coerce` of a product or an inverse, the theory's block for its term and then the step; the step
itself for any other. -/
@[expose] noncomputable def SplitClosure.answer (acc : GDetailedTrace Sig) (st : GStep Sig) :
    GDetailedTrace Sig :=
  if S.coercesProduct st then S.block acc (coerceTerm st) ++ [st] else [st]

/-- **The first pass**: a fold over the trace that keeps the new run built so far; each step's
answer is appended without the steps that would derive known knowledge again (`appendNew`). -/
@[expose] noncomputable def SplitClosure.simulate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.foldl (fun acc st => appendNew acc (S.answer acc st)) []

/-- **The redundancy elimination of the product split**: the first pass, then the second pass of
deconstruction before construction (`DeconstructionFirst.coerceKnown`). -/
@[expose] noncomputable def SplitClosure.eliminate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  DeconstructionFirst.coerceKnown (transparentTerm registry heads) (S.simulate dt)

theorem SplitClosure.simulate_snoc (dt : GDetailedTrace Sig) (st : GStep Sig) :
    S.simulate (dt ++ [st]) = appendNew (S.simulate dt) (S.answer (S.simulate dt) st) := by
  simp [SplitClosure.simulate, List.foldl_append]

end Pass

/-! ## What the first pass keeps -/

section Spec

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)}
  (hr : NormalDeduction.Requirements registry) (S : SplitClosure registry hr.deduction heads)
  (hF : FreshFacts registry hr.deduction)

include hF in
/-- **The first pass.**  On a trace that meets normal deduction, pairing, the commutative
criterion, deconstruction before construction and fresh names, the first pass is a run from the initial state
to a state that offers what the original's offers; it keeps what the run of deconstruction before
construction keeps, derives no knowledge twice, meets the product split, has the original's labels
apart from `KU` actions, and its steps are the trace's or no deconstruction at a symbol of
`single`; and it concludes `KU` of a term only where the original has it, the run concludes `KD`
of it, or the term has no fresh name. -/
theorem SplitClosure.simulate_spec {dt : GDetailedTrace Sig} {s : GState Sig}
    (h : GSteps registry initialState dt s) (hnd : normalDeduction hr.deduction dt)
    (hp : pairingCriterion registry heads dt) (hc : CommutativeDeconstruction.criterion registry dt)
    (hfirst : DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise dt)
    (hfr : freshNamesCriterion dt) :
    ∃ t, GSteps registry initialState (S.simulate dt) t ∧ s.Le t ∧
      Kept registry hr.deduction heads true (S.simulate dt) ∧ DerivedOnce (S.simulate dt) ∧
      GroupSplit.criterion S.groups (S.simulate dt) ∧
      (S.simulate dt).kuFreeLabels = dt.kuFreeLabels ∧
      (∀ a ∈ S.simulate dt, a ∈ dt ∨ ¬ IsSingle hr.deduction a) ∧
      ∀ x, kuConcludedIn (S.simulate dt) x = true →
        GFact.KU x ∈ s.persistent ∨ kdConcludedIn (S.simulate dt) x = true ∨
          x.freshFree = true := by
  obtain ⟨axioms, ps, thys, hs⟩ := hr.split
  induction h with
  | refl =>
      refine ⟨initialState, .refl _, GState.Le.refl _, Kept.nil, derivedOnce_nil,
        fun _ _ => KUBefore.nil, rfl, fun a ha => absurd ha List.not_mem_nil, fun x hx => ?_⟩
      simp [SplitClosure.simulate, kuConcludedIn] at hx
  | @ext s₀ s dt₀ st hpre hlast ih =>
      have hsub := List.sublist_append_left dt₀ [st]
      have hstmem : st ∈ dt₀ ++ [st] := List.mem_append_right _ (List.mem_singleton_self _)
      obtain ⟨ta₀, hacc, hle, hk, honce, hcrit, hlab, hfrom, hI⟩ :=
        ih (hnd.sublist hsub) (StepLocal.sublist hp hsub) (StepLocal.sublist hc hsub)
          (PairwiseOrdered.sublist hfirst hsub) (StepLocal.sublist hfr hsub)
      have hs₀s : s₀.persistent ⊆ s.persistent := hlast.persistent_subset
      have hlabdt : (dt₀ ++ [st]).kuFreeLabels = dt₀.kuFreeLabels ++ GDetailedTrace.kuFreeLabels [st] :=
        GDetailedTrace.kuFreeLabels_append _ _
      rw [SplitClosure.simulate_snoc]
      generalize hacc₀ : S.simulate dt₀ = acc₀ at hacc hk honce hcrit hlab hfrom hI
      by_cases hcp : S.coercesProduct st = true
      · -- a `coerce` of a product or an inverse: the block, then the step, which is left out
        have hco : st.lawfulRule = AttackerRules.coerce Sig := by
          simp only [SplitClosure.coercesProduct, Bool.and_eq_true, decide_eq_true_eq] at hcp
          exact hcp.1
        obtain ⟨G, hG, hhead⟩ : ∃ G ∈ S.groups, G.headedT (coerceTerm st) = true := by
          simp only [SplitClosure.coercesProduct, Bool.and_eq_true, List.any_eq_true] at hcp
          exact hcp.2
        have hKD : GFact.KD (coerceTerm st) ∈ ta₀.persistent :=
          hle.2 (hlast.persistent_premise (coerce_mem_premise hco) rfl)
        have hv : registry.theory.normTerm (coerceTerm st) = coerceTerm st :=
          Known.normal hacc (.inr hKD)
        obtain ⟨ta₁, hg, hKU, hcrit₁, hI₁⟩ := S.spec hF hacc hk hcrit hv hKD ⟨G, hG, hhead⟩
        generalize hblk : S.block acc₀ (coerceTerm st) = blk at hg hcrit₁
        have hans : S.answer acc₀ st = blk ++ [st] := by
          simp [SplitClosure.answer, hcp, hblk]
        rw [hans, appendNew_snoc]
        obtain ⟨u, hu, hle₁⟩ := appendNew_runs hacc hg.run
        have hKUu : kuConcludedIn (appendNew acc₀ blk) (coerceTerm st) = true :=
          (ku_mem_iff hu).mp (hle₁.2 hKU)
        have hred : rederives (appendNew acc₀ blk) st = true := by
          obtain ⟨a, ha, hca⟩ := kuConcludedIn_iff.mp hKUu
          simp only [rederives, Bool.or_eq_true]
          left
          simp only [mergeRedundant, decide_eq_true_eq]
          refine ⟨_, (coerce_mem_conclusion hco).mpr rfl, rfl,
            ⟨(coerce_mem_conclusion hco).mpr rfl, fun g hg => (coerce_mem_conclusion hco).mp hg,
              coerce_label_isKU hco⟩, a, ha, hca⟩
        rw [ite_eq_left hred]
        have hrun : GSteps registry initialState (acc₀ ++ blk) ta₁ := hg.steps hacc
        have hmem : ∀ x ∈ acc₀ ++ blk, x.lawfulRule ∈ registry.rules :=
          fun x hx => registry.rule_mem_of_mem ⟨_, hrun⟩ hx
        obtain ⟨kept, -, hkeq⟩ := appendNew_eq acc₀ blk
        refine ⟨u, hu, ?_, hg.kept.sublist (appendNew_sublist _ _), honce.appendNew _,
          criterion_appendNew hs blk hmem hcrit₁, ?_, fun a ha => ?_, fun x hx => ?_⟩
        · -- the state offers what the original's offers
          obtain ⟨u', htr', hle'⟩ := hlast.mono (hle.trans (hg.le.trans hle₁))
          refine hle'.trans (htr'.le_of_concluded fun f hf => ?_)
          rw [(coerce_mem_conclusion hco).mp hf]
          exact ⟨rfl, hle₁.2 hKU⟩
        · rw [kuFreeLabels_appendNew, hlab, kuFreeLabels_eq_nil_of_silent hg.silent, hlabdt,
            GDetailedTrace.kuFreeLabels_singleton_eq_nil (coerce_label_isKU hco)]
        · rcases List.mem_append.mp ((appendNew_sublist _ _).subset ha) with ha | ha
          · exact (hfrom a ha).imp_left (List.mem_append_left _)
          · exact .inr (hg.noSingle a ha)
        · -- a `KU` of the new run: the original's, a `KD` of the run, or no fresh name
          have hx' : GFact.KU x ∈ ta₁.persistent :=
            (ku_mem_iff hrun).mpr (kuConcludedIn_iff.mpr (by
              obtain ⟨a, ha, hca⟩ := kuConcludedIn_iff.mp hx
              exact ⟨a, (appendNew_sublist _ _).subset ha, hca⟩))
          rcases hI₁ x hx' with h₀ | h₁ | h₂
          · rcases hI x ((ku_mem_iff hacc).mp h₀) with h | h | h
            · exact .inl (hs₀s h)
            · refine .inr (.inl ?_)
              rw [hkeq]
              obtain ⟨a, ha, hca⟩ := kdConcludedIn_iff.mp h
              exact kdConcludedIn_iff.mpr ⟨a, List.mem_append_left _ ha, hca⟩
            · exact .inr (.inr h)
          · refine .inr (.inl (kdConcludedIn_iff.mpr ?_))
            exact concluded_appendNew blk (kdConcludedIn_iff.mp ((kd_mem_iff hrun).mp h₁))
          · exact .inr (.inr h₂)
      · -- any other step: itself, left out where it derives what the run has
        have hans : S.answer acc₀ st = [st] := by simp [SplitClosure.answer, hcp]
        rw [hans]
        have happ : appendNew acc₀ [st] = if rederives acc₀ st then acc₀ else acc₀ ++ [st] := rfl
        rw [happ]
        by_cases hred : rederives acc₀ st = true
        · rw [ite_eq_left hred]
          obtain ⟨f, hpers, ⟨-, hall, hlabKU⟩, a, ha, hfa⟩ := of_rederives hred
          refine ⟨ta₀, hacc, ?_, hk, honce, hcrit, ?_, fun a ha => (hfrom a ha).imp_left
            (List.mem_append_left _), fun x hx => ?_⟩
          · obtain ⟨ta', htr', hle'⟩ := hlast.mono hle
            refine hle'.trans (htr'.le_of_concluded fun g hg => ?_)
            rw [hall g hg]
            exact ⟨hpers, hacc.concluded_mem ha hfa hpers⟩
          · rw [hlab, hlabdt, GDetailedTrace.kuFreeLabels_singleton_eq_nil hlabKU,
              List.append_nil]
          · exact (hI x hx).imp_left fun h => hs₀s h
        · rw [ite_eq_right hred]
          obtain ⟨ta₁, htr, hle₁⟩ := hlast.mono hle
          have hnd' := hnd.1 st hstmem
          have hNA : NormalApplication hr.deduction st := hnd'.1
          have hmem : st.lawfulRule ∈ registry.rules := hlast.rule_mem
          -- the step concludes no `KD` whose `KU` the run has
          have hkd : ∀ u, GFact.KD u ∈ st.conclusion → kuConcludedIn acc₀ u = false := by
            intro u hu
            by_contra hku
            rw [Bool.not_eq_false] at hku
            rcases hI u hku with h | h | h
            · obtain ⟨a, ha, hca⟩ := kuConcludedIn_iff.mp ((ku_mem_iff hpre).mp h)
              unfold DeconstructionFirst PairwiseOrdered at hfirst
              rw [List.pairwise_append] at hfirst
              exact (hfirst.2.2 a ha st (List.mem_singleton_self _)).1 u hca hu
            · apply hred
              obtain ⟨a, ha, hca⟩ := kdConcludedIn_iff.mp h
              obtain ⟨hact, p, hcs⟩ := kd_step_shape hs hmem hu
              simp only [rederives, Bool.or_eq_true]
              right
              simp only [mergeRedundant, decide_eq_true_eq]
              refine ⟨_, hu, rfl, ⟨hu, fun g hg => ?_, fun x hx => ?_⟩, a, ha, hca⟩
              · rw [DeconstructionFirst.mem_conclusion_of_eq hcs] at hg hu
                rw [hg, hu]
              · rw [GStep.label, hact] at hx
                simp at hx
            · exact absurd h (by rw [hfr st hstmem u hu]; decide)
          refine ⟨ta₁, hacc.ext htr, hle₁, ?_, ?_, fun G hG => ?_, ?_, fun a ha => ?_,
            fun x hx => ?_⟩
          · refine hk.snoc hnd' (fun a ha => ?_) (hp st hstmem) (hc st hstmem) hkd
              (fun _ => hfr st hstmem)
            rcases hfrom a ha with ha' | hns
            · have h2 := hnd.2
              unfold PairwiseOrdered at h2
              rw [List.pairwise_append] at h2
              exact h2.2.2 a ha' st (List.mem_singleton_self _)
            · exact fun g hg hra _ => absurd ⟨g, hg, hra⟩ hns
          · have := honce.appendNew [st]
            rwa [happ, ite_eq_right hred] at this
          · -- the step keeps the split: it coerces no product
            refine (hcrit G hG).snoc (GroupSplit.need_of_step hr (S.group G hG) hacc htr
              (hcrit G hG) hNA fun hco => ?_)
            simp only [SplitClosure.coercesProduct, hco, decide_true, Bool.true_and,
              List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hcp
            exact hcp G hG
          · rw [GDetailedTrace.kuFreeLabels_append, hlab, hlabdt]
          · rcases List.mem_append.mp ha with ha | ha
            · exact (hfrom a ha).imp_left (List.mem_append_left _)
            · exact .inl (by rw [List.mem_singleton.mp ha]; exact hstmem)
          · obtain ⟨a, ha, hca⟩ := kuConcludedIn_iff.mp hx
            rcases List.mem_append.mp ha with ha | ha
            · rcases hI x (kuConcludedIn_iff.mpr ⟨a, ha, hca⟩) with h | h | h
              · exact .inl (hs₀s h)
              · obtain ⟨b, hb, hcb⟩ := kdConcludedIn_iff.mp h
                exact .inr (.inl (kdConcludedIn_iff.mpr ⟨b, List.mem_append_left _ hb, hcb⟩))
              · exact .inr (.inr h)
            · rw [List.mem_singleton.mp ha] at hca
              exact .inl ((hpre.ext hlast).concluded_mem hstmem hca rfl)

end Spec

/-! ## The elimination -/

section Eliminate

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)}
  (hr : NormalDeduction.Requirements registry) (S : SplitClosure registry hr.deduction heads)
  (hF : FreshFacts registry hr.deduction) {dt : GDetailedTrace Sig}
  (htr : registry.DetailedTraces dt) (hnd : normalDeduction hr.deduction dt)
  (hp : pairingCriterion registry heads dt) (hc : CommutativeDeconstruction.criterion registry dt)
  (hfirst : DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise dt)
  (hfr : freshNamesCriterion dt)
include hF htr hnd hp hc hfirst hfr

theorem SplitClosure.simulate_traces : registry.DetailedTraces (S.simulate dt) :=
  let ⟨_, hs⟩ := htr
  let ⟨t, ht, _⟩ := S.simulate_spec hr hF hs hnd hp hc hfirst hfr
  ⟨t, ht⟩

private theorem SplitClosure.steps_mem :
    ∀ st ∈ S.simulate dt, st.lawfulRule ∈ registry.rules :=
  fun _ hst => registry.rule_mem_of_mem (S.simulate_traces hr hF htr hnd hp hc hfirst hfr) hst

omit hF htr hnd hp hc hfirst hfr in
include hr in
private theorem kuShape' : DeconstructionFirst.KUShape registry :=
  let ⟨_, _, _, hs⟩ := hr.split
  kuShape_of_split hs

/-- The second pass keeps the conclusions and labels of the first pass, in order. -/
theorem SplitClosure.eliminate_map :
    (S.eliminate dt).map (fun st => (st.conclusion, st.label)) =
      (S.simulate dt).map fun st => (st.conclusion, st.label) :=
  DeconstructionFirst.coerceKnown_map (kuShape' hr) (S.steps_mem hr hF htr hnd hp hc hfirst hfr)

/-- **The elimination keeps the labels** that are no `KU` actions, in order. -/
theorem SplitClosure.kuFreeLabels_eliminate : (S.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by
  have := congrArg (List.map Prod.snd) (S.eliminate_map hr hF htr hnd hp hc hfirst hfr)
  simp only [List.map_map, Function.comp_def] at this
  rw [DeconstructionFirst.kuFreeLabels_of_labels this]
  let ⟨_, hs⟩ := htr
  exact (S.simulate_spec hr hF hs hnd hp hc hfirst hfr).choose_spec.2.2.2.2.2.1

/-- The elimination keeps a trace a trace of the registry. -/
theorem SplitClosure.eliminate_traces : registry.DetailedTraces (S.eliminate dt) :=
  DeconstructionFirst.coerceKnown_traces hr.normal.coerce_mem
    (S.simulate_traces hr hF htr hnd hp hc hfirst hfr)

private theorem SplitClosure.simulate_kept :
    Kept registry hr.deduction heads true (S.simulate dt) ∧ DerivedOnce (S.simulate dt) ∧
      GroupSplit.criterion S.groups (S.simulate dt) :=
  let ⟨_, hs⟩ := htr
  let ⟨_, _, _, hk, ho, hcr, _⟩ := S.simulate_spec hr hF hs hnd hp hc hfirst hfr
  ⟨hk, ho, hcr⟩

/-- **The elimination's result meets the product split**: the first pass establishes it, and the
second keeps the labels. -/
theorem SplitClosure.eliminate_split : GroupSplit.criterion S.groups (S.eliminate dt) := by
  have := congrArg (List.map Prod.snd) (S.eliminate_map hr hF htr hnd hp hc hfirst hfr)
  simp only [List.map_map, Function.comp_def] at this
  exact GroupSplit.criterion_of_labels this (S.simulate_kept hr hF htr hnd hp hc hfirst hfr).2.2

/-- **The elimination's result meets deconstruction before construction**: it puts the `coerce`
at every term that is not transparent (`DeconstructionFirst.of_coerced`). -/
theorem SplitClosure.eliminate_criterion :
    DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise
      (S.eliminate dt) := by
  have hmap := congrArg (List.map Prod.fst) (S.eliminate_map hr hF htr hnd hp hc hfirst hfr)
  simp only [List.map_map, Function.comp_def] at hmap
  have ha := DeconstructionFirst.PairwiseOrdered.of_map_conclusion
    (R := fun A B => ∀ t, GFact.KU t ∈ A → GFact.KD t ∉ B) hmap
    (S.simulate_kept hr hF htr hnd hp hc hfirst hfr).1.first
  have hb := DeconstructionFirst.coerceKnown_kuAfterKD (kuShape' hr)
    (transparent := transparentTerm registry heads) (S.steps_mem hr hF htr hnd hp hc hfirst hfr)
  exact DeconstructionFirst.of_coerced _ (List.Pairwise.and ha hb)

/-- **The elimination's result meets the fresh-names criterion.** -/
theorem SplitClosure.eliminate_freshNames : freshNamesCriterion (S.eliminate dt) :=
  freshNamesCriterion_conclusionOnly _ _ (S.eliminate_map hr hF htr hnd hp hc hfirst hfr).symm
    ((S.simulate_kept hr hF htr hnd hp hc hfirst hfr).1.freshNames rfl)

omit hF htr hnd hp hc hfirst hfr in
/-- A step of the second pass's result is a step of the first pass's, or a `coerce` of a term
that is no application of a transparent head. -/
theorem SplitClosure.mem_eliminate {b : GStep Sig} (hb : b ∈ S.eliminate dt) :
    b ∈ S.simulate dt ∨ (b.lawfulRule = AttackerRules.coerce Sig ∧
      ∀ t, GFact.KU t ∈ b.conclusion → transparentTerm registry heads t = false) := by
  obtain ⟨pre, st₁, hpf, hm⟩ := GDetailedTrace.mem_rewrite hb
  rw [List.mem_singleton] at hm
  subst hm
  have hst₁ : st₁ ∈ S.simulate dt := hpf.subset (by simp)
  unfold DeconstructionFirst.coerceKnownStep
  split
  · rename_i u hu
    split
    · rename_i hcnd
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcnd
      refine .inr ⟨rfl, fun t ht => ?_⟩
      have : GFact.KU t = GFact.KU (st₁.theory.normTerm u) := by
        simpa [DeconstructionFirst.coerceAt, AttackerRules.coerce, GStep.conclusion,
          DeconstructionFirst.evalT_KU'] using ht
      rw [GFact.KU.injEq] at this
      obtain ⟨p, -, rfl⟩ := DeconstructionFirst.kuConclusion?_spec hu
      rw [this, st₁.theory.normTerm_idempotent]
      exact hcnd.1.2
    · exact .inl hst₁
  · exact .inl hst₁

/-- **The elimination's result meets the criteria before it**: normal deduction, pairing,
deconstruction at the first argument of a commutative symbol, and the merges. -/
theorem SplitClosure.eliminate_kept :
    normalDeduction hr.deduction (S.eliminate dt) ∧
      pairingCriterion registry heads (S.eliminate dt) ∧
      CommutativeDeconstruction.criterion registry (S.eliminate dt) ∧
      MergedBy GFact.isKU (S.eliminate dt) ∧ MergedBy GFact.isKD (S.eliminate dt) := by
  obtain ⟨hk, ho, -⟩ := S.simulate_kept hr hF htr hnd hp hc hfirst hfr
  have hsg : ∀ g ∈ hr.deduction.single, hr.deduction.inT g = true ∧ 0 < Sig.funArity g :=
    fun g hg => hr.single_spec hg
  have hout : ∀ b, b.lawfulRule = AttackerRules.coerce Sig → OutsideTheory hr.deduction b :=
    fun b hb => outsideTheory_of_coerce hb
  have hsub : List.Sublist ((S.eliminate dt).map fun st => (st.conclusion, st.label))
      ((S.simulate dt).map fun st => (st.conclusion, st.label)) := by
    rw [S.eliminate_map hr hF htr hnd hp hc hfirst hfr]
  refine ⟨⟨fun b hb => ?_, ?_⟩, fun b hb => ?_, fun b hb => ?_,
    MergedBy.of_map_sublist hsub ho.1, MergedBy.of_map_sublist hsub ho.2⟩
  · rcases S.mem_eliminate hr hb with h | ⟨h, -⟩
    · exact hk.deduction.1 b h
    · exact (hout b h).normal
  · unfold SplitClosure.eliminate DeconstructionFirst.coerceKnown
    refine PairwiseOrdered.rewrite hk.deduction.2 fun pre st _ => ?_
    unfold DeconstructionFirst.coerceKnownStep
    split
    · split
      · exact .inr fun x hx y => by
          rw [List.mem_singleton.mp hx]
          exact (outsideTheory_of_coerce rfl).single hsg y
      · exact .inl rfl
    · exact .inl rfl
  · rcases S.mem_eliminate hr hb with h | ⟨-, hnt⟩
    · exact hk.pairing b h
    · intro _ h hh args hlen hku
      have := hnt _ hku
      rw [transparentTerm, headFor_isSome registry heads hh hlen] at this
      cases this
  · rcases S.mem_eliminate hr hb with h | ⟨h, -⟩
    · exact hk.commutative b h
    · intro f _ hr'
      rw [h] at hr'
      exact coerce_ne_kdTheoryRule hr'

end Eliminate



/-! ## The criterion among a model's criteria -/

/-- The elimination of `splitStep`, and its facts. -/
@[expose] noncomputable def splitPass {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)}
    (R : Requirements registry heads) (F : FreshRequirements registry R.deduction.deduction) :
    RedundancyStep.Pass registry (Builtin.freshOrderCriteria registry heads R F).NonRedundant
      (GroupSplit.criterion R.split.groups) where
  eliminate := R.split.eliminate
  valid dt hv h :=
    have h' := Builtin.nonRedundant_iff_freshOrder.mp h
    hv.of_kuFreeLabels
      (R.split.eliminate_traces R.deduction F.facts hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2.1
        h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2)
      (R.split.kuFreeLabels_eliminate R.deduction F.facts hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2.1
        h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2)
  establishes dt hv h :=
    have h' := Builtin.nonRedundant_iff_freshOrder.mp h
    R.split.eliminate_split R.deduction F.facts hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2.1
      h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2
  preserves dt hv h := by
    have h' := Builtin.nonRedundant_iff_freshOrder.mp h
    obtain ⟨hnd, hpair, hcomm, hku, hkd⟩ := R.split.eliminate_kept R.deduction F.facts hv.1
      h'.2.1 h'.2.2.1 h'.2.2.2.2.2.1 h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2
    exact Builtin.nonRedundant_iff_freshOrder.mpr
      ⟨R.deduction.normalConstruction_of_normalDeduction
        (R.split.eliminate_traces R.deduction F.facts hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2.1
          h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2) hnd,
        hnd, hpair, hku, hkd, hcomm,
        R.split.eliminate_criterion R.deduction F.facts hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2.1
          h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2,
        R.split.eliminate_freshNames R.deduction F.facts hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2.1
          h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2⟩
  labels dt hv h :=
    have h' := Builtin.nonRedundant_iff_freshOrder.mp h
    R.split.kuFreeLabels_eliminate R.deduction F.facts hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2.1
      h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2

/-- **The product split, as a redundancy criterion** on top of the built-in criteria with
deconstruction before construction and fresh names (`Builtin.freshOrderCriteria`): its
elimination's result meets them, and the split of the theory's groups (`Requirements.split`). -/
@[expose] def splitStep {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)}
    (R : Requirements registry heads) (F : FreshRequirements registry R.deduction.deduction) :
    RedundancyStep registry (Builtin.freshOrderCriteria registry heads R F).NonRedundant where
  criterion := GroupSplit.criterion R.split.groups
  eliminate := (splitPass R F).exists

end DeductionOrder

/-- **The built-in redundancy criteria up to the product split**: those with normal deduction
(`Builtin.deductionCriteria`:
normal construction, normal deduction, pairing, the merges, deconstruction at the first argument
of a commutative symbol), then deconstruction before construction with fresh names
(`DeductionOrder.freshStep`, Tamarin's N6 and its forbidden-`KD` condition), then the product split
(`DeductionOrder.splitStep`, Tamarin's conditions on products and inverses), for a registry that
passes their requirements (`DeductionOrder.Requirements` and `DeductionOrder.FreshRequirements`).
The split reads the groups the theory supplies (`DeductionOrder.Requirements.split`), none
without a group. -/
@[expose] def Builtin.splitCriteria (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) :
    RedundancyCriteria registry :=
  (Builtin.freshOrderCriteria registry heads R F).extend (DeductionOrder.splitStep R F)

/-- The traces the built-in criteria up to the split keep: those of the criteria with
deconstruction before construction and fresh names (`Builtin.nonRedundant_iff_freshOrder`) on
which a product's or an inverse's `KU` comes after the `KU` of its atoms, in the theory's
groups. -/
theorem Builtin.nonRedundant_iff_split {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    {dt : GDetailedTrace Sig} :
    (Builtin.splitCriteria registry heads R F).NonRedundant dt ↔
      normalConstructionCriterion R.deduction.normal.inT dt ∧
        normalDeduction R.deduction.deduction dt ∧ pairingCriterion registry heads dt ∧
        MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise dt ∧
        freshNamesCriterion dt ∧
        GroupSplit.criterion R.split.groups dt := by
  constructor
  · intro h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := Builtin.nonRedundant_iff_freshOrder.mp h.1
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h.2⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
    exact ⟨Builtin.nonRedundant_iff_freshOrder.mpr ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, h₉⟩

/-- **The checker's evidence for the criteria up to the split**: that of the criteria below it
(`Builtin.freshOrderEvidence`), and eager splitting of a product's or an inverse's `KU` in the
split's groups (`Reduction.kuImplicit`, `checkKuGroupReduction`).  Its certificate is
`Builtin.splitEvidence_sound`. -/
@[expose, instance_reducible]
def Builtin.splitEvidence (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (_hm : MergeFacts registry)
    (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) :
    Refutation.Checker.ReductionEvidence (Builtin.splitCriteria registry heads R F)
    where
  transparent := heads.map fun h => (h.f, h.arity)
  kuUnique := true
  kdUnique := true
  kdBeforeKu := true
  freshNames := true
  splitGroups := R.split.groups
  constructionNormal := R.deduction.irreducibleAt
  constructionNormalAC := R.deduction.irreducibleACAt

/-- **The certificate of `Builtin.splitEvidence`**, as that of `Builtin.freshOrderEvidence`, the
criteria with the split keeping fewer traces; and the split's groups split, with the coefficient
law and the inverse the theory proves of each (`GroupSplit.Group`). -/
theorem Builtin.splitEvidence_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (hm : MergeFacts registry)
    (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _
      (Builtin.splitCriteria registry heads R F)
      (Builtin.splitEvidence registry heads hm R F) := by
  have hn : ∀ dt, (Builtin.splitCriteria registry heads R F).NonRedundant dt →
      (Builtin.freshOrderCriteria registry heads R F).NonRedundant dt :=
    fun _ h => h.1
  have h := Builtin.freshOrderEvidence_sound registry heads hm R F
  exact @Refutation.Checker.ReductionEvidenceSound.mk Sig _ registry _ _
    (Builtin.splitEvidence registry heads hm R F)
    (fun p hp => (h.transparent_sound p hp).weaken hn)
    (fun hk => (h.kuUnique_sound hk).weaken hn) (fun hk => (h.kdUnique_sound hk).weaken hn)
    (fun hk => (h.kdBeforeKu_sound hk).weaken hn) (fun _ hu => nomatch hu)
    (fun G hG => ⟨(R.split.group G hG).law, let ⟨i, hi, _⟩ := (R.split.group G hG).inv; ⟨i, hi⟩,
      fun _ _ hn => hn.2 G hG⟩)
    (fun g hg => (h.constructionNormal_sound g hg).weaken hn)
    (fun g hg => (h.constructionNormalAC_sound g hg).weaken hn)

end Tamalean.Metatheory
