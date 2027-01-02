module

public import Tamalean.Metatheory.Theories.NormalForm.Deduction
import Tamalean.Metatheory.Search.RegistryFacts

/-!
# Blocks under an invariant

A theory's closures, one per symbol, are proved once for two invariants on the run, as a `Mode`:
normal deduction (`Mode.plain`), and what the first pass of deconstruction before construction
keeps (`ModeKept.lean`).

A mode says which blocks extend a run (`Ext`) and gives the steps the closures take: `KU` of a
known term, a normal construction, a deconstruction that reads the first argument and concludes a
term it may (`CanKD`), and the construction from public names of a term the mode does not
deconstruct to (`Free`).  `Mode.Closes` is the closure under the mode.  Both modes build from
public names (`Mode.BuildsPublic`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kdConcludedIn kd_mem_iff kuConcludedIn)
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

/-- **The run has `u` as `KD` from a step that is no deconstruction at a symbol of `G`**: a symbol
that follows every symbol outside `G` may read it. -/
def ReadableAt (G : Sig.FunSym → Prop) (acc : GDetailedTrace Sig) (u : Sig.GTerm) : Prop :=
  ∃ st ∈ acc, GFact.KD u ∈ st.conclusion ∧
    ∀ g i, G g → st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig g i

/-- A term readable at a set of symbols is readable at a smaller one. -/
theorem ReadableAt.mono {G G' : Sig.FunSym → Prop} {acc : GDetailedTrace Sig} {u : Sig.GTerm}
    (h : ReadableAt G acc u) (hG : ∀ g, G' g → G g) : ReadableAt G' acc u :=
  let ⟨st, hst, hKD, hn⟩ := h
  ⟨st, hst, hKD, fun g i hg => hn g i (hG g hg)⟩

/-- It stays readable when the run goes on. -/
theorem ReadableAt.append {G : Sig.FunSym → Prop} {acc : GDetailedTrace Sig} {u : Sig.GTerm}
    (h : ReadableAt G acc u) (blk : GDetailedTrace Sig) : ReadableAt G (acc ++ blk) u :=
  let ⟨st, hst, h⟩ := h
  ⟨st, List.mem_append_left _ hst, h⟩

/-- **The deconstruction that reads the first argument**, as a step of normal deduction with the
tests `D`, at a symbol of a theory with whose tests `D₀` they agree: from `KD` of that argument and
`KU` of the others it concludes `KD` of the application's normal form, and nothing else. -/
theorem Extends.deconstruction_first {D₀ : TheoryDeduction Sig}
    (hok : NormalConstruction.okB registry D₀.inT = true) (hA : D.AgreesOn D₀)
    {acc : GDetailedTrace Sig} (hnd : normalDeduction D acc) {t : GState Sig} {g : Sig.FunSym}
    (hg : D₀.inT g = true) {c : Sig.GTerm} {r : List Sig.GTerm}
    (hlen : (c :: r).length = Sig.funArity g)
    (hargs : ∀ a ∈ c :: r, registry.theory.normTerm a = a) (hKD : GFact.KD c ∈ t.persistent)
    (hKU : ∀ a ∈ r, GFact.KU a ∈ t.persistent) (hadm : D₀.admits g 0 c r = true)
    (hnf : ∀ p ∈ D₀.notFollows, p.2 = g → ∀ a ∈ acc,
      a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 → GFact.KD c ∉ a.conclusion) :
    ∃ st t', Extends registry D acc t [st] t' ∧
      st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g 0 ∧
      GFact.KD (registry.theory.normTerm (.func g (c :: r))) ∈ t'.persistent ∧
      ∀ f, f ∈ st.conclusion ↔ f = GFact.KD (registry.theory.normTerm (.func g (c :: r))) := by
  have hgd := NormalConstruction.okB_not_destructor hok hg
  have hi : 0 < Sig.funArity g := by rw [← hlen]; simp
  have h0 : registry.theory.normTerm (argVal (c :: r) ⟨0⟩) = c := by
    simpa [argVal] using hargs c (by simp)
  have hr : ((List.range (Sig.funArity g)).erase 0).map
      (fun k => registry.theory.normTerm (argVal (c :: r) ⟨k⟩)) = r := by
    rw [← hlen, List.length_cons, List.range_succ_eq_map, List.erase_cons_head, List.map_map]
    refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
    simpa [argVal, List.getD_eq_getElem?_getD, h₂] using hargs r[k] (by simp)
  obtain ⟨t', he, hres⟩ := Extends.deconstruction (D := D)
    (NormalConstruction.okB_kdTheory_mem hok hg hgd hi) hnd hlen hi (t := t)
    (fun k hk => by
      rw [hargs _ (List.getElem_mem hk)]
      match k, hk with
      | 0, _ => simpa using hKD
      | k + 1, hk => exact hKU _ (by simp))
    (by rw [hA.admits g hg, h0, hr]; exact hadm)
    (fun _ p hp hpg => by rw [h0]; exact hnf p ((hA.notFollows p (.inr (hpg ▸ hg))).mp hp) hpg)
  refine ⟨_, t', he, rfl, hres, fun f => ?_⟩
  rw [deconstruction_mem_conclusion (g := g) (i := 0) rfl]
  show f = GFact.KD (registry.theory.normTerm
    (.func g (constructionArgs (argVal (c :: r)) g))) ↔ _
  rw [constructionArgs_argVal hlen]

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
  /-- An admitted deconstruction that reads the first argument, to a term it may conclude. -/
  dstep : ∀ {acc t g c r}, GSteps registry initialState acc t → Inv acc →
    D₀.inT g = true → (c :: r).length = Sig.funArity g →
    (∀ a ∈ c :: r, registry.theory.normTerm a = a) → GFact.KD c ∈ t.persistent →
    (∀ a ∈ r, GFact.KU a ∈ t.persistent) → D₀.admits g 0 c r = true →
    (∀ p ∈ D₀.notFollows, p.2 = g → ∀ a ∈ acc,
      a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 → GFact.KD c ∉ a.conclusion) →
    CanKD t (registry.theory.normTerm (.func g (c :: r))) →
    ∃ blk t', Ext acc t blk t' ∧
      GFact.KD (registry.theory.normTerm (.func g (c :: r))) ∈ t'.persistent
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

/-- **Terms each of which a block can make known beside what any block makes known are known
together** after one. -/
theorem knowAll {acc : GDetailedTrace Sig} {t : GState Sig} (hnd : M.Inv acc) :
    ∀ xs : List Sig.GTerm, (∀ x ∈ xs, ∀ {blk t₁}, M.Ext acc t blk t₁ →
      ∃ blk' t', M.Ext acc t blk' t' ∧ t₁.Le t' ∧ Known t' x) →
    ∃ blk t', M.Ext acc t blk t' ∧ ∀ x ∈ xs, Known t' x
  | [], _ => ⟨[], t, M.refl hnd t, fun _ h => absurd h List.not_mem_nil⟩
  | x :: xs, hx => by
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := knowAll hnd xs (fun y hy => hx y (by simp [hy]))
      obtain ⟨blk₂, t₂, he₂, hle, hk₂⟩ := hx x (by simp) he₁
      refine ⟨blk₂, t₂, he₂, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hk₂
      · exact (hk₁ y hy).mono hle.2

/-- **A normal application closes**: `KU` of each argument, then the construction. -/
theorem closes_of_normal {acc : GDetailedTrace Sig} {t : GState Sig} {g : Sig.FunSym}
    {args : List Sig.GTerm} (hacc : GSteps registry initialState acc t) (hnd : M.Inv acc)
    (hg : D₀.inT g = true) (hlen : args.length = Sig.funArity g)
    (hargs : ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a)
    (hN : D₀.normalApp g args = true) : M.Closes acc t g args := by
  obtain ⟨b₁, t₁, he₁, hKU, -⟩ := toKUAll hacc hnd args fun v hv => (hargs v hv).2
  obtain ⟨b₂, t₂, he₂, hres⟩ := M.construct (he₁.steps hacc) he₁.criterion hg hlen
    (fun a ha => ⟨(hargs a ha).1, hKU a ha⟩) hN
  exact ⟨_, t₂, he₁.trans he₂, .inl hres⟩

/-- **An application whose symbol may read its first argument closes** (`ReadableAt`): by its
construction, or, after `KU` of each argument, by the deconstruction that reads the first, or, for
a `Free` application, by its construction from public names. -/
theorem closes_of_readable
    (hsplit : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
    {g : Sig.FunSym} (hg : D₀.inT g = true) {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hnd : M.Inv acc) (honce : DerivedOnce acc)
    {c : Sig.GTerm} {r : List Sig.GTerm} (hlen : (c :: r).length = Sig.funArity g)
    (hargs : ∀ a ∈ c :: r, registry.theory.normTerm a = a ∧ Known t a)
    (hadm : D₀.normalApp g (c :: r) = false → D₀.admits g 0 c r = true)
    {G : Sig.FunSym → Prop} (hc : ReadableAt G acc c)
    (hG : ∀ p ∈ D₀.notFollows, p.2 = g → G p.1) : M.Closes acc t g (c :: r) := by
  by_cases hN : D₀.normalApp g (c :: r) = true
  · exact closes_of_normal hacc hnd hg hlen hargs hN
  obtain ⟨b₁, t₁, he₁, hKU, hs₁⟩ := toKUAll hacc hnd (c :: r) fun v hv => (hargs v hv).2
  have hacc₁ := he₁.steps hacc
  by_cases hk : Known t₁ (registry.theory.normTerm (.func g (c :: r)))
  · exact ⟨b₁, t₁, he₁, hk⟩
  by_cases hF : M.Free (registry.theory.normTerm (.func g (c :: r)))
  · obtain ⟨b₂, t₂, he₂, hres⟩ := M.free hacc₁ he₁.criterion hg hlen
      (fun a ha => .inl (hKU a ha)) hF
    exact ⟨_, t₂, he₁.trans he₂, .inl hres⟩
  obtain ⟨st, hst, hKD, hn⟩ := hc
  have hkd : kdConcludedIn acc c = true := by
    simp only [kdConcludedIn, List.any_eq_true, decide_eq_true_eq]
    exact ⟨st, hst, hKD⟩
  obtain ⟨b₂, t₂, he₂, hres⟩ := M.dstep hacc₁ he₁.criterion hg hlen (fun a ha => (hargs a ha).1)
    (he₁.le.2 ((kd_mem_iff hacc).mpr hkd)) (fun a ha => hKU a (List.mem_cons_of_mem _ ha))
    (hadm (Bool.eq_false_iff.mpr hN))
    (fun p hp hpg a ha hr hKDa => by
      rcases List.mem_append.mp ha with ha | ha
      · obtain rfl := kd_unique hsplit hacc honce ha hst hKDa hKD
        exact hn _ 0 (hG p hp hpg) hr
      · exact hs₁ a ha ⟨p, (M.agrees.notFollows p (.inr (hpg ▸ hg))).mpr hp, hr⟩)
    (M.canKD hacc₁ he₁.criterion hk hF)
  exact ⟨_, t₂, he₁.trans he₂, .inr hres⟩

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
  dstep _ hnd hg hlen hargs hKD hKU hadm hnf _ :=
    let ⟨_, t', he, _, hres, _⟩ :=
      Extends.deconstruction_first hok hA hnd hg hlen hargs hKD hKU hadm hnf
    ⟨_, t', he, hres⟩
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
