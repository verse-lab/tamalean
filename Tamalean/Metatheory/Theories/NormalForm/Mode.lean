module

public import Tamalean.Metatheory.Theories.NormalForm.Deduction
import Tamalean.Metatheory.Proof.Sources.Deduction
import Tamalean.Metatheory.Search.RegistryFacts

/-!
# Blocks under an invariant

A theory's closures, one per symbol, are proved once for two invariants on the run, as a `Mode`:
normal deduction (`Mode.plain`), and what the first pass of deconstruction before construction
keeps (`ModeKept.lean`).

A mode says which blocks extend a run (`Ext`) and gives the steps the closures take: `KU` of a
known term, a normal construction, a deconstruction at the first position of a term it may
conclude (`CanKD`), and the construction from public names of a term the mode does not
deconstruct to (`Free`).  `Mode.Closes` is the closure under the mode.  Both modes build from public
names (`Mode.BuildsPublic`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kdConcludedIn kd_mem_iff kuConcludedIn ku_mem_iff)
open Tamalean.Metatheory.DeductionOrder (Unfollowed)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Runs -/

section Runs

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : TheoryDeduction Sig}

/-- The state after a transition. -/
theorem transition_eq_next {s t : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st t) :
    t = ⟨s.linear - filterLinear st.premise + filterLinear st.conclusion,
      s.persistent ∪ filterPersistent st.conclusion⟩ := by
  cases h
  simp only [Multiset.add_sub_cancel_right]

/-- **Runs are deterministic**: a run from a state ends in one state. -/
theorem steps_functional {s : GState Sig} :
    ∀ {dt : GDetailedTrace Sig} {t t' : GState Sig},
      GSteps registry s dt t → GSteps registry s dt t' → t = t' := by
  intro dt
  induction dt using List.reverseRecOn with
  | nil => intro t t' h h'; rw [h.nil_inv, h'.nil_inv]
  | append_singleton dt st ih =>
      intro t t' h h'
      obtain ⟨u, hu, hut⟩ := h.snoc_inv
      obtain ⟨u', hu', hut'⟩ := h'.snoc_inv
      obtain rfl := ih hu hu'
      rw [transition_eq_next hut, transition_eq_next hut']

/-- A run split in two: its first part runs to some state, from which the second runs. -/
theorem steps_split {s : GState Sig} (dt₁ : GDetailedTrace Sig) :
    ∀ {dt₂ : GDetailedTrace Sig} {u : GState Sig}, GSteps registry s (dt₁ ++ dt₂) u →
      ∃ m, GSteps registry s dt₁ m ∧ GSteps registry m dt₂ u := by
  intro dt₂
  induction dt₂ using List.reverseRecOn with
  | nil => intro u h; exact ⟨u, by simpa using h, .refl u⟩
  | append_singleton dt₂ st ih =>
      intro u h
      rw [← List.append_assoc] at h
      obtain ⟨v, hv, hvu⟩ := h.snoc_inv
      obtain ⟨m, hm, hmv⟩ := ih hv
      exact ⟨m, hm, .ext hmv hvu⟩

/-- A longer run knows what its prefix concluded. -/
theorem knownIn_append {pre : GDetailedTrace Sig} {u : Sig.GTerm} (suf : GDetailedTrace Sig)
    (h : knownIn pre u = true) : knownIn (pre ++ suf) u = true := by
  simp only [knownIn, kuConcludedIn, kdConcludedIn, Bool.or_eq_true, List.any_append,
    List.any_eq_true, Bool.or_eq_true] at h ⊢
  rcases h with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
  · exact .inl (.inl ⟨a, ha, h⟩)
  · exact .inr (.inl ⟨a, ha, h⟩)

/-- **A block, filtered by `appendNew`**: a sublist of it that runs after the run as the block
does, to a state that offers at least as much, and with which the run derives nothing twice. -/
theorem appendNew_filter {acc blk : GDetailedTrace Sig} {t t' : GState Sig}
    (hacc : GSteps registry initialState acc t) (honce : DerivedOnce acc)
    (hrun : GSteps registry t blk t') :
    ∃ blk' t'', GSteps registry t blk' t'' ∧ t'.Le t'' ∧ DerivedOnce (acc ++ blk') ∧
      blk'.Sublist blk := by
  obtain ⟨kept, hsub, heq⟩ := appendNew_eq acc blk
  obtain ⟨u, hu, hle⟩ := appendNew_runs hacc hrun
  rw [heq] at hu
  obtain ⟨m, hm, hmu⟩ := steps_split acc hu
  obtain rfl := steps_functional hacc hm
  refine ⟨kept, u, hmu, hle, ?_, hsub⟩
  rw [← heq]
  exact honce.appendNew blk

/-- **A block, filtered by `appendNew`**, extends the run as the block does. -/
theorem Extends.filter {acc blk : GDetailedTrace Sig} {t t' : GState Sig}
    (hacc : GSteps registry initialState acc t) (honce : DerivedOnce acc)
    (he : Extends registry D acc t blk t') :
    ∃ blk' t'', Extends registry D acc t blk' t'' ∧ t'.Le t'' ∧ DerivedOnce (acc ++ blk') := by
  obtain ⟨kept, u, hmu, hle, honce', hsub⟩ := appendNew_filter hacc honce he.run
  exact ⟨kept, u, ⟨hmu, he.le.trans hle,
    he.criterion.sublist (List.Sublist.append_left hsub acc),
    fun st hst => he.silent st (hsub.subset hst)⟩, hle, honce'⟩

/-- **A block for each state the run ends in, under hypotheses `H` on it, is a block for the
run.** -/
theorem exists_block_gen {acc : GDetailedTrace Sig} {H : GState Sig → Prop}
    {P : GState Sig → GDetailedTrace Sig → GState Sig → Prop}
    (h : ∀ t, GSteps registry initialState acc t → H t → ∃ blk t', P t blk t') :
    ∃ blk, ∀ t, GSteps registry initialState acc t → H t → ∃ t', P t blk t' := by
  by_cases hex : ∃ t, GSteps registry initialState acc t ∧ H t
  · obtain ⟨t, ht, hH⟩ := hex
    obtain ⟨blk, t', hP⟩ := h t ht hH
    refine ⟨blk, fun t₁ ht₁ _ => ?_⟩
    obtain rfl := steps_functional ht ht₁
    exact ⟨t', hP⟩
  · exact ⟨[], fun t ht hH => absurd ⟨t, ht, hH⟩ hex⟩

/-- **One step of a run that derives nothing twice concludes `KD u`.** -/
theorem kd_unique (hsplit : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
    {acc : GDetailedTrace Sig}
    {t : GState Sig} (hacc : GSteps registry initialState acc t) (honce : DerivedOnce acc)
    {a b : GStep Sig} (ha : a ∈ acc) (hb : b ∈ acc) {u : Sig.GTerm}
    (hua : GFact.KD u ∈ a.conclusion) (hub : GFact.KD u ∈ b.conclusion) : a = b := by
  obtain ⟨axioms, ps, thys, unions, hs⟩ := hsplit
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  obtain rfl := kdConcluded_unique hs.kdDerivesB ⟨t, hacc⟩ honce.2 hi hj hua hub
  rfl

/-- A step of the run that concludes `KD u` makes it known. -/
theorem kd_mem_of_step {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {st : GStep Sig} (hst : st ∈ acc)
    {u : Sig.GTerm} (h : GFact.KD u ∈ st.conclusion) : GFact.KD u ∈ t.persistent :=
  (kd_mem_iff hacc).mpr (by
    simp only [kdConcludedIn, List.any_eq_true, decide_eq_true_eq]
    exact ⟨st, hst, h⟩)

/-- **A step that concludes nothing the run concluded** keeps a run that derives nothing
twice. -/
theorem derivedOnce_snoc {acc : GDetailedTrace Sig} {st : GStep Sig} (honce : DerivedOnce acc)
    (hnew : ∀ a ∈ acc, ∀ f ∈ st.conclusion, f ∉ a.conclusion) : DerivedOnce (acc ++ [st]) := by
  unfold DerivedOnce MergedBy PairwiseOrdered
  exact ⟨List.pairwise_append.mpr ⟨honce.1, List.pairwise_singleton _ _,
      fun a ha b hb f hf _ _ => by
        rw [List.mem_singleton.mp hb] at hf
        exact hnew a ha f hf⟩,
    List.pairwise_append.mpr ⟨honce.2, List.pairwise_singleton _ _,
      fun a ha b hb f hf _ _ => by
        rw [List.mem_singleton.mp hb] at hf
        exact hnew a ha f hf⟩⟩

/-- What a deconstruction at the first position reads: `KD` of the first argument, `KU` of the
others. -/
theorem premises_of_keys {args : List Sig.GTerm} {t : GState Sig}
    (hargs : ∀ a ∈ args, registry.theory.normTerm a = a)
    (hkeys : ∀ a ∈ args.tail, GFact.KU a ∈ t.persistent)
    (hkd : GFact.KD (argVal args ⟨0⟩) ∈ t.persistent) :
    ∀ k (hk : k < args.length),
      (if k = 0 then GFact.KD (registry.theory.normTerm args[k])
        else GFact.KU (registry.theory.normTerm args[k])) ∈ t.persistent := by
  intro k hk
  rw [hargs _ (List.getElem_mem hk)]
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_length_pos (Nat.zero_lt_of_lt hk)
  match k, hk with
  | 0, _ => simpa [argVal] using hkd
  | k + 1, hk => exact hkeys _ (by simp)

/-- The deconstruction at the first position of `g(args)` concludes `KD` of its normal form,
and nothing else. -/
theorem deconstructionStep_conclusion {g : Sig.FunSym} {hgd : Sig.isDestructor g = false}
    {args : List Sig.GTerm} (hlen : args.length = Sig.funArity g) {f : GFact Sig} :
    f ∈ (deconstructionStep registry g 0 hgd args).conclusion ↔
      f = GFact.KD (registry.theory.normTerm (.func g args)) := by
  rw [deconstruction_mem_conclusion (st := deconstructionStep registry g 0 hgd args)
    (g := g) (i := 0) rfl]
  show f = GFact.KD (registry.theory.normTerm
    (.func g (constructionArgs (argVal args) g))) ↔ _
  rw [constructionArgs_argVal hlen]

/-- The value of a list of arguments at a position below its length. -/
theorem argVal_lt {args : List Sig.GTerm} {k : Nat} (hk : k < args.length) :
    argVal args ⟨k⟩ = args[k] := by
  simp [argVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

variable (registry D) in
/-- **The first argument may be read as `KD`**: a step of `acc` concluded `KD` of it, its
deconstruction is admitted, and no step of `acc` that it may not follow concluded it. -/
def UsableKD (acc : GDetailedTrace Sig) (g : Sig.FunSym) (args : List Sig.GTerm) : Prop :=
  0 < Sig.funArity g ∧ kdConcludedIn acc (argVal args ⟨0⟩) = true ∧
    D.admits g 0 (registry.theory.normTerm (argVal args ⟨0⟩))
      (((List.range (Sig.funArity g)).erase 0).map fun k =>
        registry.theory.normTerm (argVal args ⟨k⟩)) = true ∧
    ∀ p ∈ D.notFollows, p.2 = g → ∀ a ∈ acc,
      a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 →
        GFact.KD (registry.theory.normTerm (argVal args ⟨0⟩)) ∉ a.conclusion

end Runs

/-! ## Modes -/

/-- **An invariant on runs and the blocks that keep it**, with the steps the closures take.  The
run meets the tests `D`; the closures are those of the theory whose tests are `D₀`, with which `D`
agrees at `D₀`'s symbols (`agrees`) and whose other steps land off `D₀`'s layer (`landsOff`).
The steps at the theory's symbols are stated with `D₀`'s tests. -/
structure Mode (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D D₀ : TheoryDeduction Sig) where
  agrees : D.AgreesOn D₀
  landsOff : D.LandsOff registry.theory D₀
  /-- What the run keeps. -/
  Inv : GDetailedTrace Sig → Prop
  /-- The block `blk` extends the run `acc`, which ends in `t`, to `t'`, and keeps `Inv`. -/
  Ext : GDetailedTrace Sig → GState Sig → GDetailedTrace Sig → GState Sig → Prop
  /-- The terms the mode builds from public names instead of deconstructing to them. -/
  Free : Sig.GTerm → Prop
  /-- The terms a deconstruction may conclude in a state. -/
  CanKD : GState Sig → Sig.GTerm → Prop
  deduction : ∀ {acc}, Inv acc → normalDeduction D acc
  refl : ∀ {acc}, Inv acc → ∀ t, Ext acc t [] t
  trans : ∀ {acc b₁ b₂ : GDetailedTrace Sig} {t t₁ t₂ : GState Sig},
    Ext acc t b₁ t₁ → Ext (acc ++ b₁) t₁ b₂ t₂ → Ext acc t (b₁ ++ b₂) t₂
  run : ∀ {acc blk t t'}, Ext acc t blk t' → GSteps registry t blk t'
  le : ∀ {acc blk t t'}, Ext acc t blk t' → t.Le t'
  inv : ∀ {acc blk t t'}, Ext acc t blk t' → Inv (acc ++ blk)
  /-- The block filtered by `appendNew`, with which the run derives nothing twice. -/
  filter : ∀ {acc blk : GDetailedTrace Sig} {t t' : GState Sig},
    GSteps registry initialState acc t → DerivedOnce acc → Ext acc t blk t' →
    ∃ blk' t'', Ext acc t blk' t'' ∧ t'.Le t'' ∧ DerivedOnce (acc ++ blk')
  /-- `KU` of a known term, without a step some step may not follow. -/
  toKU : ∀ {acc t v}, GSteps registry initialState acc t → Inv acc → Known t v →
    ∃ blk t', Ext acc t blk t' ∧ GFact.KU v ∈ t'.persistent ∧ ∀ st ∈ blk, ¬ Unfollowed D st
  /-- A normal construction at a symbol of the theory. -/
  construct : ∀ {acc t g args}, GSteps registry initialState acc t → Inv acc →
    D₀.inT g = true → args.length = Sig.funArity g →
    (∀ a ∈ args, registry.theory.normTerm a = a ∧ GFact.KU a ∈ t.persistent) →
    D₀.normalApp g args = true →
    ∃ blk t', Ext acc t blk t' ∧ GFact.KU (registry.theory.normTerm (.func g args)) ∈ t'.persistent
  /-- An admitted deconstruction at the first position, of a term it may conclude. -/
  dstep : ∀ {acc t g args}, GSteps registry initialState acc t → Inv acc →
    D₀.inT g = true → args.length = Sig.funArity g → 0 < Sig.funArity g →
    (∀ a ∈ args, registry.theory.normTerm a = a) → (∀ a ∈ args.tail, GFact.KU a ∈ t.persistent) →
    GFact.KD (argVal args ⟨0⟩) ∈ t.persistent →
    D₀.admits g 0 (registry.theory.normTerm (argVal args ⟨0⟩))
      (((List.range (Sig.funArity g)).erase 0).map fun k =>
        registry.theory.normTerm (argVal args ⟨k⟩)) = true →
    (∀ p ∈ D₀.notFollows, p.2 = g → ∀ a ∈ acc,
      a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 →
        GFact.KD (registry.theory.normTerm (argVal args ⟨0⟩)) ∉ a.conclusion) →
    CanKD t (registry.theory.normTerm (.func g args)) →
    ∃ st t', Ext acc t [st] t' ∧ st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g 0 ∧
      GFact.KD (registry.theory.normTerm (.func g args)) ∈ t'.persistent ∧
      ∀ f, f ∈ st.conclusion ↔ f = GFact.KD (registry.theory.normTerm (.func g args))
  /-- The construction of a `Free` application of known terms from public names. -/
  free : ∀ {acc t g args}, GSteps registry initialState acc t → Inv acc →
    D₀.inT g = true → args.length = Sig.funArity g → (∀ a ∈ args, Known t a) →
    Free (registry.theory.normTerm (.func g args)) →
    ∃ blk t', Ext acc t blk t' ∧ GFact.KU (registry.theory.normTerm (.func g args)) ∈ t'.persistent
  /-- A deconstruction may conclude a term that is not known and not `Free`. -/
  canKD : ∀ {acc t u}, GSteps registry initialState acc t → Inv acc → ¬ Known t u → ¬ Free u →
    CanKD t u

namespace Mode

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D D₀ : TheoryDeduction Sig}

section Ext

variable {M : Mode registry D D₀} {acc blk b₂ : GDetailedTrace Sig} {t t' t₂ : GState Sig}

theorem Ext.trans (h₁ : M.Ext acc t blk t') (h₂ : M.Ext (acc ++ blk) t' b₂ t₂) :
    M.Ext acc t (blk ++ b₂) t₂ :=
  M.trans h₁ h₂

theorem Ext.le (h : M.Ext acc t blk t') : t.Le t' := M.le h

theorem Ext.criterion (h : M.Ext acc t blk t') : M.Inv (acc ++ blk) := M.inv h

theorem Ext.steps (h : M.Ext acc t blk t') (hacc : GSteps registry initialState acc t) :
    GSteps registry initialState (acc ++ blk) t' :=
  hacc.append (M.run h)

end Ext

variable (M : Mode registry D D₀)

/-- **A block under the mode extends the run `acc`, which ends in `t`, to one that knows
`g(args)↓`.** -/
def Closes (acc : GDetailedTrace Sig) (t : GState Sig) (g : Sig.FunSym)
    (args : List Sig.GTerm) : Prop :=
  ∃ blk t', M.Ext acc t blk t' ∧ Known t' (registry.theory.normTerm (.func g args))

/-- **The closure at `g` under the mode `M`**, on every run that keeps it and derives nothing
twice. -/
def ClosesAt (g : Sig.FunSym) : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {args : List Sig.GTerm},
    GSteps registry initialState acc t → M.Inv acc → DerivedOnce acc →
    args.length = Sig.funArity g →
    (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
    M.Closes acc t g args

variable {M}

/-- A construction of the run at a symbol of the theory is a normal application. -/
theorem normalApp_of_construction {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hnd : M.Inv acc) {st : GStep Sig} (hst : st ∈ acc)
    {g : Sig.FunSym} (hg : D₀.inT g = true)
    (hr : st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g) :
    D₀.normalApp g ((constructionArgs st.valuation g).map registry.theory.normTerm) = true := by
  have h := ((M.deduction hnd).1 st hst).1 g (M.agrees.inT g hg) hr
  rwa [hacc.step_theory st hst, M.agrees.normalApp g hg] at h

/-- A known application closes with no block. -/
theorem closes_of_known {acc : GDetailedTrace Sig} {t : GState Sig} {g : Sig.FunSym}
    {args : List Sig.GTerm} (hnd : M.Inv acc)
    (h : Known t (registry.theory.normTerm (.func g args))) : M.Closes acc t g args :=
  ⟨[], t, M.refl hnd t, h⟩

/-- **`KU` of known terms**, without a step some step may not follow. -/
theorem toKUAll {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hnd : M.Inv acc) :
    ∀ vs : List Sig.GTerm, (∀ v ∈ vs, Known t v) →
      ∃ blk t', M.Ext acc t blk t' ∧ (∀ v ∈ vs, GFact.KU v ∈ t'.persistent) ∧
        ∀ st ∈ blk, ¬ Unfollowed D st
  | [], _ => ⟨[], t, M.refl hnd t, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
  | v :: vs, hk => by
      obtain ⟨b₁, t₁, he₁, hv, hs₁⟩ := M.toKU hacc hnd (hk v (List.mem_cons_self ..))
      obtain ⟨b₂, t₂, he₂, hvs, hs₂⟩ := toKUAll (he₁.steps hacc) he₁.criterion vs
        fun w hw => (hk w (List.mem_cons_of_mem _ hw)).mono he₁.le.2
      refine ⟨b₁ ++ b₂, t₂, he₁.trans he₂, fun w hw => ?_, fun st hst => ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact he₂.le.2 hv
        · exact hvs w hw
      · rcases List.mem_append.mp hst with h | h
        · exact hs₁ st h
        · exact hs₂ st h

/-- **Terms each known after any extension of the run are known together** after one. -/
theorem knowAll {acc : GDetailedTrace Sig} {t : GState Sig} (hnd : M.Inv acc) :
    ∀ xs : List Sig.GTerm, (∀ x ∈ xs, ∀ {blk t₁}, M.Ext acc t blk t₁ →
      ∃ blk' t', M.Ext (acc ++ blk) t₁ blk' t' ∧ Known t' x) →
    ∃ blk t', M.Ext acc t blk t' ∧ ∀ x ∈ xs, Known t' x
  | [], _ => ⟨[], t, M.refl hnd t, fun _ h => absurd h List.not_mem_nil⟩
  | x :: xs, hx => by
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := knowAll hnd xs (fun y hy => hx y (by simp [hy]))
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := hx x (by simp) he₁
      refine ⟨blk₁ ++ blk₂, t₂, he₁.trans he₂, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hk₂
      · exact (hk₁ y hy).mono he₂.le.2

/-- **`KU` of a term known after a block**, by a filtered block after it. -/
theorem ext_toKU {acc blk : GDetailedTrace Sig} {t t' : GState Sig}
    (hacc : GSteps registry initialState acc t) (he : M.Ext acc t blk t')
    (honce : DerivedOnce (acc ++ blk)) {v : Sig.GTerm} (hv : Known t' v) :
    ∃ blk' t'', M.Ext acc t (blk ++ blk') t'' ∧ t'.Le t'' ∧ DerivedOnce (acc ++ (blk ++ blk')) ∧
      GFact.KU v ∈ t''.persistent := by
  have hacc₁ := he.steps hacc
  obtain ⟨b, u, heb, hKU, -⟩ := M.toKU hacc₁ he.criterion hv
  obtain ⟨b', u', heb', hle, honce'⟩ := M.filter hacc₁ honce heb
  exact ⟨b', u', he.trans heb', heb'.le, by simpa [List.append_assoc] using honce', hle.2 hKU⟩

section Cases

variable {acc : GDetailedTrace Sig} {t : GState Sig} {g : Sig.FunSym} {args : List Sig.GTerm}
  (hacc : GSteps registry initialState acc t) (hnd : M.Inv acc) (hg : D₀.inT g = true)
  (hlen : args.length = Sig.funArity g)
  (hargs : ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a)
include hacc hnd hg hlen hargs

/-- **A normal application closes**: `KU` of each argument, then the construction. -/
theorem closes_of_normal (hN : D₀.normalApp g args = true) : M.Closes acc t g args := by
  obtain ⟨b₁, t₁, he₁, hKU, -⟩ := toKUAll hacc hnd args fun v hv => (hargs v hv).2
  obtain ⟨b₂, t₂, he₂, hres⟩ := M.construct (he₁.steps hacc) he₁.criterion hg hlen
    (fun a ha => ⟨(hargs a ha).1, hKU a ha⟩) hN
  exact ⟨_, t₂, he₁.trans he₂, .inl hres⟩

/-- **An application with a first argument an admitted deconstruction may read closes**: `KU` of
each argument, then the deconstruction, or, for a `Free` application, its construction from
public names. -/
theorem closes_of_usable (hU : UsableKD registry D₀ acc g args) : M.Closes acc t g args := by
  obtain ⟨hi, hkd, hadm, hnf⟩ := hU
  obtain ⟨b₁, t₁, he₁, hKU, hs₁⟩ := toKUAll hacc hnd args fun v hv => (hargs v hv).2
  have hacc₁ := he₁.steps hacc
  by_cases hk : Known t₁ (registry.theory.normTerm (.func g args))
  · exact ⟨b₁, t₁, he₁, hk⟩
  by_cases hF : M.Free (registry.theory.normTerm (.func g args))
  · obtain ⟨b₂, t₂, he₂, hres⟩ := M.free hacc₁ he₁.criterion hg hlen
      (fun a ha => .inl (hKU a ha)) hF
    exact ⟨_, t₂, he₁.trans he₂, .inl hres⟩
  obtain ⟨st, t₂, he₂, -, hKD, -⟩ := M.dstep hacc₁ he₁.criterion hg hlen hi
    (fun a ha => (hargs a ha).1) (fun a ha => hKU a (List.mem_of_mem_tail ha))
    (he₁.le.2 ((kd_mem_iff hacc).mpr hkd)) hadm
    (fun p hp hpg a ha hr => by
      rcases List.mem_append.mp ha with ha | ha
      · exact hnf p hp hpg a ha hr
      · exact absurd ⟨p, (M.agrees.notFollows p (.inr (hpg ▸ hg))).mpr hp, hr⟩ (hs₁ a ha))
    (M.canKD hacc₁ he₁.criterion hk hF)
  exact ⟨_, t₂, he₁.trans he₂, .inr hKD⟩

end Cases

/-- **A term the run has as `KD` from a step that is no deconstruction at the first position of
`g`, read last**: its application to a known normal form at a symbol of arity two closes, by the
construction or by the deconstruction that reads it. -/
theorem readLastAt (hsplit : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
    {g : Sig.FunSym} (hg : D₀.inT g = true) (har : Sig.funArity g = 2)
    {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hnd : M.Inv acc) (honce : DerivedOnce acc)
    {c r : Sig.GTerm} (hcn : registry.theory.normTerm c = c)
    (hrn : registry.theory.normTerm r = r)
    (hadm : D₀.normalApp g [c, r] = false → D₀.admits g 0 c [r] = true)
    {st : GStep Sig} (hst : st ∈ acc) (hKD : GFact.KD c ∈ st.conclusion)
    (hng : ∀ p ∈ D₀.notFollows, p.2 = g →
      st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig p.1 0)
    (hck : Known t c) (hrk : Known t r) : M.Closes acc t g [c, r] := by
  have hargs : ∀ a ∈ [c, r], registry.theory.normTerm a = a ∧ Known t a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h <;> rw [h]
    · exact ⟨hcn, hck⟩
    · exact ⟨hrn, hrk⟩
  have hlen : [c, r].length = Sig.funArity g := by simp [har]
  by_cases hN : D₀.normalApp g [c, r] = true
  · exact closes_of_normal hacc hnd hg hlen hargs hN
  have hr2 : (List.range 2).erase 0 = [1] := by decide
  refine closes_of_usable hacc hnd hg hlen hargs ⟨by rw [har]; omega, ?_, ?_, ?_⟩
  · simp only [kdConcludedIn, List.any_eq_true, decide_eq_true_eq]
    exact ⟨st, hst, by simpa [argVal] using hKD⟩
  · simpa [har, hr2, argVal, hcn, hrn] using hadm (Bool.eq_false_iff.mpr hN)
  · intro p hp hpg a ha hr hKDa
    simp only [argVal_lt (show 0 < [c, r].length by simp), List.getElem_cons_zero, hcn] at hKDa
    obtain rfl := kd_unique hsplit hacc honce ha hst hKDa hKD
    exact hng p hp hpg hr

end Mode

/-! ## Normal deduction -/

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D D₀ : TheoryDeduction Sig}

/-- **Normal deduction as a mode**: the blocks that extend the run (`Extends`), and no term built
from public names.  It reads normal construction's check at `D₀`'s symbols (`okB`) and the
registry's shape. -/
def Mode.plain (hok : NormalConstruction.okB registry D₀.inT = true)
    (hsplit : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
    (hA : D.AgreesOn D₀) (hL : D.LandsOff registry.theory D₀) : Mode registry D D₀ where
  agrees := hA
  landsOff := hL
  Inv := normalDeduction D
  Ext := Extends registry D
  Free _ := False
  CanKD _ _ := True
  deduction h := h
  refl h t := Extends.refl h t
  trans h₁ h₂ := h₁.trans h₂
  run h := h.run
  le h := h.le
  inv h := h.criterion
  filter hacc honce he := Extends.filter hacc honce he
  toKU {acc t v} hacc hnd hk := by
    obtain ⟨t', he, hKU⟩ := coerceTo_extends (D := D) (NormalConstruction.okB_parts hok).1 hacc hk
      hnd (fun _ h => h)
    refine ⟨_, t', he, hKU, fun st hst ⟨g, _, hr⟩ => ?_⟩
    unfold coerceTo at hst
    split at hst
    · cases hst
    · rw [List.mem_singleton.mp hst] at hr
      exact coerce_ne_kdTheoryRule hr
  construct {acc t g args} hacc hnd hg hlen hargs hN := by
    have hgd := NormalConstruction.okB_not_destructor hok hg
    obtain ⟨_, _, _, _, hs⟩ := hsplit
    obtain ⟨t', he, hres⟩ := Extends.construction (D := D) (kuApply_mem_of_split hs hgd)
      hnd hlen (t := t) (fun a ha => by rw [(hargs a ha).1]; exact (hargs a ha).2)
      (fun _ => by
        rw [show args.map registry.theory.normTerm = args from
          (List.map_congr_left fun a ha => (hargs a ha).1).trans (List.map_id args),
          hA.normalApp g hg]
        exact hN)
    exact ⟨_, t', he, hres⟩
  dstep {acc t g args} hacc hnd hg hlen hi hargs hkeys hkd hadm hnf _ := by
    have hgd := NormalConstruction.okB_not_destructor hok hg
    obtain ⟨t', he, hres⟩ := Extends.deconstruction (D := D)
      (NormalConstruction.okB_kdTheory_mem hok hg hgd hi) hnd hlen hi (t := t)
      (premises_of_keys hargs hkeys hkd) (by rw [hA.admits g hg]; exact hadm)
      (fun _ p hp hpg => hnf p ((hA.notFollows p (.inr (hpg ▸ hg))).mp hp) hpg)
    exact ⟨_, t', he, rfl, hres, fun f => deconstructionStep_conclusion hlen⟩
  free _ _ _ _ _ h := h.elim
  canKD _ _ _ _ := trivial

/-- **The mode builds from public names** every normal form without a fresh name that has a
construction, after every run from the initial state that keeps its invariant. -/
def Mode.BuildsPublic (M : Mode registry D D₀) : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {u : Sig.GTerm},
    GSteps registry initialState acc t → M.Inv acc → registry.theory.normTerm u = u →
    u.freshFree = true → u.Constructible →
    ∃ blk t', M.Ext acc t blk t' ∧ GFact.KU u ∈ t'.persistent

/-- Normal deduction builds from public names (`Extends.ofConstruction`). -/
theorem Mode.plain_buildsPublic {hok : NormalConstruction.okB registry D₀.inT = true}
    {hsplit : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions}
    {hA : D.AgreesOn D₀}
    {hL : D.LandsOff registry.theory D₀} (hF : DeductionOrder.FreshFacts registry D) :
    (Mode.plain hok hsplit hA hL).BuildsPublic :=
  fun _ hnd hu hff hc => ⟨_, Extends.ofConstruction hF hnd hu hff hc⟩

end Tamalean.Metatheory.Theories.NormalForm
