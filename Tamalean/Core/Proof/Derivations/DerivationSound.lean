import Tamalean.Engine.Proof.Derivations.Derivation
import Tamalean.Core.Normalized.WitnessSound
import Tamalean.Core.Proof.Checker.RedundancyBuiltin
import Tamalean.Core.Proof.Sources.SourceSetsSound

/-!
# Recorded derivations run: the certificates

A source case names the derivation it stands for, and `DerivationShape.run` (`Derivation.lean`)
runs it on an instance.  This file proves what the steps it returns are.

**A derivation run** (`Derivation.Run`) is a sequence of steps of the trace, threaded through
the state and through what the attacker knows.  Each step fires, derives one attacker fact that
the knowledge before it lacks (`GStep.Derives`: it concludes that fact alone and logs only `KU`),
and meets the redundancy criteria on single steps: a `coerce` is of no transparent application
(pairing), and a `KD` under the fresh-names criterion is of a term with a fresh name.  It
consumes nothing, except that an `irecv` consumes the output it receives.  A step concluding
`KD t` comes with the knowledge lacking `KU t` where deconstruction comes before construction.

**The certificate of a case** (`FactSourceCase.DerivationSound`) says that whatever `run` returns
at an instance of the case is such a run, from every state that supplies the case's ingredient
facts and that the knowledge agrees with, to a state that yields the queried fact, and that the
knowledge it returns is the knowledge the run ends with.  It is proved per shape of derivation
and not per case (`DerivationShape.run_sound`): `run` checks the steps it emits at the instance,
so the certificate holds for every case that records a derivation whose path crosses no symbol
of the theory, over a structural normalizer (`FactSourceCase.derivationSound`).

**The shapes modulo the equations** (`extractModulo`, `extractLiftModulo`,
`DerivationShape.modulo`) have no certificate here, and the statements below exclude them.  A
step of a deconstruction rule of the theory reaches a term that is no argument of the term it
deconstructs, which the proof for an extraction uses (`Chain.subterm`), and a model with such
rules has no structural normalizer.  Their steps are still checked at the instance by `run`, and
a trace built from them is checked as every witness is.

Three points where the statement follows what `run` does:

* **the ingredient facts** (`Knowledge.Supplies`).  The state need not hold the output of an
  extraction whose `KD` is known: the extraction resumes there, and the output was consumed
  when it was received.  Nor need it hold `KD` of a term without a fresh name, which the lift
  does not read;
* **the queried fact** (`Derivation.Yields`).  Under the fresh-names criterion an extraction to
  `KD t`, for a `t` without a fresh name, builds `KU t` from public names: the state then holds
  `KU t` and not `KD t`, which no trace the criteria keep has;
* **the instance** is well-formed and built from constructors.  A construction step concludes
  the application at the declared arity, in normal form, so at any other instance a step may
  conclude another fact than the one it is for.

**A list of sources is exact** (`ExactSources`) when every case of every instantiation of each of
its refinements records a derivation with its certificate (`SourceRefinement.Exact`).  The class
is found by instance search, as `CertifiedSources` is.

Nothing here is about the merges or the ordering of deconstruction before construction as
criteria of a trace: those relate pairs of steps, also of different derivations.  A run gives
what an assembly of derivations needs for them: each step's fact is new to the knowledge
(`Derivation.Run.mergedKU`, `mergedKD` for the steps of one run).  Between derivations, the
solved check reads the steps a case records in the context (`FactSourceCase.concluded`, `built`):
**a list of sources records its attacker steps** (`StepRecordingSources`) when every case records
those of its derivation (`FactSourceCase.RecordsSteps`).
-/

namespace Tamalean.Core

open Tamalean.Core.Witness Tamalean.Core.Refutation.Checker Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}

/-! ## What the attacker knows, and the state -/

namespace Knowledge

@[simp] theorem addKU_ku (K : Knowledge Sig) (t : Sig.GTerm) : (K.addKU t).ku = t :: K.ku := rfl

@[simp] theorem addKU_kd (K : Knowledge Sig) (t : Sig.GTerm) : (K.addKU t).kd = K.kd := rfl

@[simp] theorem addKD_ku (K : Knowledge Sig) (t : Sig.GTerm) : (K.addKD t).ku = K.ku := rfl

@[simp] theorem addKD_kd (K : Knowledge Sig) (t : Sig.GTerm) : (K.addKD t).kd = t :: K.kd := rfl

/-- **The knowledge agrees with the state**: the state holds `KU` of every term of `ku` and `KD`
of every term of `kd`. -/
def Agrees (K : Knowledge Sig) (s : GState Sig) : Prop :=
  (∀ t ∈ K.ku, GFact.KU t ∈ s.persistent) ∧ ∀ t ∈ K.kd, GFact.KD t ∈ s.persistent

/-- **The state supplies the first ingredient fact of a derivation.**  An output is among the
linear facts, or was received already (its `KD` is known: the extraction resumes there).  A `KD`
is among the persistent facts, unless its term has no fresh name (the lift builds such a term
from public names).  Any other fact is a persistent fact of the state. -/
def SuppliesFirst (K : Knowledge Sig) (s : GState Sig) : GFact Sig → Prop
  | .Out o => GFact.Out o ∈ s.linear ∨ o ∈ K.kd
  | .KD t => GFact.KD t ∈ s.persistent ∨ t.freshFree = true
  | f => f.isPersistent = true ∧ f ∈ s.persistent

/-- **The state supplies the ingredient facts of a derivation**: the first as `SuppliesFirst`
says, and every other one (a key's `KU`) as a persistent fact of the state. -/
def Supplies (K : Knowledge Sig) (s : GState Sig) : List (GFact Sig) → Prop
  | [] => True
  | f :: keys => K.SuppliesFirst s f ∧ ∀ g ∈ keys, g.isPersistent = true ∧ g ∈ s.persistent

/-- A state that supplies `KU` of each term has them. -/
theorem Supplies.ku {K : Knowledge Sig} {s : GState Sig} {args : List Sig.GTerm}
    (h : K.Supplies s (args.map GFact.KU)) : ∀ a ∈ args, GFact.KU a ∈ s.persistent := by
  cases args with
  | nil => intro a ha; cases ha
  | cons b bs =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1.2
      · exact (h.2 _ (List.mem_map_of_mem ha)).2

end Knowledge

/-- An argument of an application is smaller than the application. -/
theorem GTerm.sizeOf_lt_of_mem {TSig : GTermSignature} {f : TSig.FunSym}
    {args : List (GTerm TSig)} {a : GTerm TSig} (h : a ∈ args) :
    sizeOf a < sizeOf (GTerm.func f args) := by
  have := List.sizeOf_lt_of_mem h
  rw [GTerm.func.sizeOf_spec]
  omega

namespace Derivation

/-- `t` is an application of one of the heads, with its arity: a term the lift takes apart and
rebuilds, and never coerces. -/
def transparentAt (heads : List (Sig.FunSym × Nat)) : Sig.GTerm → Bool
  | .func f args => heads.contains (f, args.length)
  | _ => false

/-! ## A derivation run -/

/-- **One step of a derivation**, from the state `s` with the knowledge `K` to the state `s'`
with the knowledge `K'`, under the criteria data `D`.  `B` holds of the terms the derivation may
build: conclude `KU` of by a step that is no `coerce`. -/
inductive Step (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (B : Sig.GTerm → Prop) :
    GState Sig → Knowledge Sig → GStep Sig → GState Sig → Knowledge Sig → Prop
  /-- A step that derives `KU t`, which the knowledge lacks, and consumes nothing.  If it is a
  `coerce`, `t` is no transparent application; if it is not, the derivation may build `t`. -/
  | ku {s s' : GState Sig} {K : Knowledge Sig} {st : GStep Sig} {t : Sig.GTerm}
      (fires : GTransition registry s st s') (derives : st.Derives (.KU t)) (new : t ∉ K.ku)
      (quiet : filterLinear st.premise = 0)
      (pairing : st.lawfulRule = AttackerRules.coerce Sig →
        transparentAt D.transparent t = false)
      (kind : st.lawfulRule = AttackerRules.coerce Sig ∨ B t) :
      Step registry D B s K st s' (K.addKU t)
  /-- A step that derives `KD t`, which the knowledge lacks, and consumes nothing.  Where
  deconstruction comes before construction, `KU t` is not known; under the fresh-names
  criterion, `t` has a fresh name. -/
  | kd {s s' : GState Sig} {K : Knowledge Sig} {st : GStep Sig} {t : Sig.GTerm}
      (fires : GTransition registry s st s') (derives : st.Derives (.KD t)) (new : t ∉ K.kd)
      (quiet : filterLinear st.premise = 0)
      (ordered : D.kdBeforeKu = true → t ∉ K.ku)
      (named : D.freshNames = true → t.freshFree = false) :
      Step registry D B s K st s' (K.addKD t)
  /-- A step that receives the output `t`: it consumes `Out t`, its one premise, and derives
  `KD t`, as `kd` does. -/
  | receive {s s' : GState Sig} {K : Knowledge Sig} {st : GStep Sig} {t : Sig.GTerm}
      (fires : GTransition registry s st s') (derives : st.Derives (.KD t)) (new : t ∉ K.kd)
      (consumes : st.premise = {GFact.Out t})
      (ordered : D.kdBeforeKu = true → t ∉ K.ku)
      (named : D.freshNames = true → t.freshFree = false) :
      Step registry D B s K st s' (K.addKD t)

/-- **A derivation run**: steps of a trace, one after the other, through the state and through
what the attacker knows (`Step`). -/
inductive Run (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (B : Sig.GTerm → Prop) :
    GState Sig → Knowledge Sig → GDetailedTrace Sig → GState Sig → Knowledge Sig → Prop
  | nil (s : GState Sig) (K : Knowledge Sig) : Run registry D B s K [] s K
  | cons {s s₁ s' : GState Sig} {K K₁ K' : Knowledge Sig} {st : GStep Sig}
      {dt : GDetailedTrace Sig} (step : Step registry D B s K st s₁ K₁)
      (rest : Run registry D B s₁ K₁ dt s' K') : Run registry D B s K (st :: dt) s' K'

section RunLemmas

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {B B' : Sig.GTerm → Prop}
  {s s₁ s' : GState Sig} {K K₁ K' : Knowledge Sig} {st : GStep Sig}
  {dt dt₁ dt₂ : GDetailedTrace Sig}

namespace Step

theorem transition (h : Step registry D B s K st s' K') : GTransition registry s st s' := by
  cases h <;> assumption

/-- The fact a step derives: `KU t` or `KD t`, its only conclusion, with only `KU` logged. -/
theorem derives (h : Step registry D B s K st s' K') :
    ∃ t, st.Derives (.KU t) ∨ st.Derives (.KD t) := by
  cases h with
  | ku _ d => exact ⟨_, .inl d⟩
  | kd _ d => exact ⟨_, .inr d⟩
  | receive _ d => exact ⟨_, .inr d⟩

theorem label_isKU (h : Step registry D B s K st s' K') : ∀ a ∈ st.label, a.isKU = true := by
  obtain ⟨t, d | d⟩ := h.derives <;> exact d.2.2

/-- A step may build more, if the derivation may. -/
theorem mono (hB : ∀ t, B t → B' t) (h : Step registry D B s K st s' K') :
    Step registry D B' s K st s' K' := by
  cases h with
  | ku f d n q p k => exact .ku f d n q p (k.imp_right (hB _))
  | kd f d n q o m => exact .kd f d n q o m
  | receive f d n c o m => exact .receive f d n c o m

/-- The knowledge after a step agrees with the state after it. -/
theorem agrees (h : Step registry D B s K st s' K') (hag : K.Agrees s) : K'.Agrees s' := by
  have hsub := h.transition.persistent_subset
  cases h with
  | ku fires d =>
      refine ⟨fun u hu => ?_, fun u hu => hsub (hag.2 u hu)⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact fires.concluded_mem d.1 rfl
      · exact hsub (hag.1 u hu)
  | kd fires d =>
      refine ⟨fun u hu => hsub (hag.1 u hu), fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact fires.concluded_mem d.1 rfl
      · exact hsub (hag.2 u hu)
  | receive fires d =>
      refine ⟨fun u hu => hsub (hag.1 u hu), fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact fires.concluded_mem d.1 rfl
      · exact hsub (hag.2 u hu)

/-- The `KU` known after a step: what was known, and what the step concludes. -/
theorem mem_ku (h : Step registry D B s K st s' K') {u : Sig.GTerm} :
    u ∈ K'.ku ↔ u ∈ K.ku ∨ GFact.KU u ∈ st.conclusion := by
  cases h with
  | ku _ d =>
      simp only [Knowledge.addKU_ku, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact .inr d.1
        · exact .inl h
      · rintro (h | h)
        · exact .inr h
        · exact .inl (GFact.KU.inj (d.2.1 _ h))
  | kd _ d =>
      simp only [Knowledge.addKD_ku]
      exact ⟨.inl, fun h => h.elim id fun h => nomatch d.2.1 _ h⟩
  | receive _ d =>
      simp only [Knowledge.addKD_ku]
      exact ⟨.inl, fun h => h.elim id fun h => nomatch d.2.1 _ h⟩

/-- The `KD` known after a step: what was known, and what the step concludes. -/
theorem mem_kd (h : Step registry D B s K st s' K') {u : Sig.GTerm} :
    u ∈ K'.kd ↔ u ∈ K.kd ∨ GFact.KD u ∈ st.conclusion := by
  cases h with
  | ku _ d =>
      simp only [Knowledge.addKU_kd]
      exact ⟨.inl, fun h => h.elim id fun h => nomatch d.2.1 _ h⟩
  | kd _ d =>
      simp only [Knowledge.addKD_kd, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact .inr d.1
        · exact .inl h
      · rintro (h | h)
        · exact .inr h
        · exact .inl (GFact.KD.inj (d.2.1 _ h))
  | receive _ d =>
      simp only [Knowledge.addKD_kd, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact .inr d.1
        · exact .inl h
      · rintro (h | h)
        · exact .inr h
        · exact .inl (GFact.KD.inj (d.2.1 _ h))

/-- A step concludes no `KU` fact the knowledge before it has. -/
theorem ku_new (h : Step registry D B s K st s' K') {u : Sig.GTerm}
    (hu : GFact.KU u ∈ st.conclusion) : u ∉ K.ku := by
  cases h with
  | ku _ d n => rw [GFact.KU.inj (d.2.1 _ hu)]; exact n
  | kd _ d => exact nomatch d.2.1 _ hu
  | receive _ d => exact nomatch d.2.1 _ hu

/-- A step concludes no `KD` fact the knowledge before it has. -/
theorem kd_new (h : Step registry D B s K st s' K') {u : Sig.GTerm}
    (hu : GFact.KD u ∈ st.conclusion) : u ∉ K.kd := by
  cases h with
  | ku _ d => exact nomatch d.2.1 _ hu
  | kd _ d n => rw [GFact.KD.inj (d.2.1 _ hu)]; exact n
  | receive _ d n => rw [GFact.KD.inj (d.2.1 _ hu)]; exact n

end Step

namespace Run

/-- One step is a run. -/
theorem single (h : Step registry D B s K st s' K') : Run registry D B s K [st] s' K' :=
  .cons h (.nil _ _)

/-- **Runs compose.** -/
theorem append (h₁ : Run registry D B s K dt₁ s₁ K₁) (h₂ : Run registry D B s₁ K₁ dt₂ s' K') :
    Run registry D B s K (dt₁ ++ dt₂) s' K' := by
  induction h₁ with
  | nil => exact h₂
  | cons step _ ih => exact .cons step (ih h₂)

/-- A run may build more, if the derivation may. -/
theorem mono (hB : ∀ t, B t → B' t) (h : Run registry D B s K dt s' K') :
    Run registry D B' s K dt s' K' := by
  induction h with
  | nil => exact .nil _ _
  | cons step _ ih => exact .cons (step.mono hB) ih

/-- **A derivation run is a run of the registry.** -/
theorem steps (h : Run registry D B s K dt s' K') : GSteps registry s dt s' := by
  induction h with
  | nil => exact .refl _
  | cons step _ ih => exact GSteps.cons step.transition ih

/-- **The knowledge a run ends with agrees with the state it ends in.** -/
theorem agrees (h : Run registry D B s K dt s' K') (hag : K.Agrees s) : K'.Agrees s' := by
  induction h with
  | nil => exact hag
  | cons step _ ih => exact ih (step.agrees hag)

/-- A run keeps every persistent fact. -/
theorem persistent_subset (h : Run registry D B s K dt s' K') : s.persistent ⊆ s'.persistent :=
  h.steps.persistent_subset

/-- **The `KU` known after a run**: what was known, and what its steps conclude. -/
theorem mem_ku (h : Run registry D B s K dt s' K') {u : Sig.GTerm} :
    u ∈ K'.ku ↔ u ∈ K.ku ∨ ∃ st ∈ dt, GFact.KU u ∈ st.conclusion := by
  induction h with
  | nil => simp
  | cons step _ ih =>
      rw [ih, step.mem_ku]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto

/-- **The `KD` known after a run**: what was known, and what its steps conclude. -/
theorem mem_kd (h : Run registry D B s K dt s' K') {u : Sig.GTerm} :
    u ∈ K'.kd ↔ u ∈ K.kd ∨ ∃ st ∈ dt, GFact.KD u ∈ st.conclusion := by
  induction h with
  | nil => simp
  | cons step _ ih =>
      rw [ih, step.mem_kd]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto

theorem ku_subset (h : Run registry D B s K dt s' K') {u : Sig.GTerm} (hu : u ∈ K.ku) :
    u ∈ K'.ku :=
  h.mem_ku.mpr (.inl hu)

theorem kd_subset (h : Run registry D B s K dt s' K') {u : Sig.GTerm} (hu : u ∈ K.kd) :
    u ∈ K'.kd :=
  h.mem_kd.mpr (.inl hu)

/-- **Every step of a run derives one attacker fact**, its only conclusion, and logs only
`KU`. -/
theorem derives (h : Run registry D B s K dt s' K') :
    ∀ st ∈ dt, ∃ t, st.Derives (.KU t) ∨ st.Derives (.KD t) := by
  induction h with
  | nil => intro st hst; cases hst
  | cons step _ ih =>
      intro st hst
      rcases List.mem_cons.mp hst with rfl | hst
      · exact step.derives
      · exact ih st hst

/-- **A run logs only `KU` actions.** -/
theorem label_isKU (h : Run registry D B s K dt s' K') :
    ∀ st ∈ dt, ∀ a ∈ st.label, a.isKU = true := by
  intro st hst
  obtain ⟨t, d | d⟩ := h.derives st hst <;> exact d.2.2

/-- A run adds nothing to the labels without `KU` actions. -/
theorem kuFreeLabels (h : Run registry D B s K dt s' K') : dt.kuFreeLabels = [] := by
  induction h with
  | nil => rfl
  | @cons _ _ _ _ _ _ st dt step _ ih =>
      rw [show st :: dt = [st] ++ dt from rfl, GDetailedTrace.kuFreeLabels_append,
        GDetailedTrace.kuFreeLabels_singleton_eq_nil step.label_isKU, ih, List.nil_append]

/-- **A step of a run consumes nothing, or is the receipt of an output**: its one premise is
`Out t`, and it derives `KD t`. -/
theorem premise_linear (h : Run registry D B s K dt s' K') :
    ∀ st ∈ dt, filterLinear st.premise = 0 ∨
      ∃ t, st.premise = {GFact.Out t} ∧ st.Derives (.KD t) := by
  induction h with
  | nil => intro st hst; cases hst
  | cons step _ ih =>
      intro st hst
      rcases List.mem_cons.mp hst with rfl | hst
      · cases step with
        | ku _ _ _ q => exact .inl q
        | kd _ _ _ q => exact .inl q
        | receive _ d _ c => exact .inr ⟨_, c, d⟩
      · exact ih st hst

/-- **No step of a run concludes a `KU` fact the knowledge had before the run.** -/
theorem ku_new (h : Run registry D B s K dt s' K') :
    ∀ st ∈ dt, ∀ u, GFact.KU u ∈ st.conclusion → u ∉ K.ku := by
  induction h with
  | nil => intro st hst; cases hst
  | cons step rest ih =>
      intro st hst u hu hk
      rcases List.mem_cons.mp hst with rfl | hst
      · exact step.ku_new hu hk
      · exact ih st hst u hu (step.mem_ku.mpr (.inl hk))

/-- **No step of a run concludes a `KD` fact the knowledge had before the run.** -/
theorem kd_new (h : Run registry D B s K dt s' K') :
    ∀ st ∈ dt, ∀ u, GFact.KD u ∈ st.conclusion → u ∉ K.kd := by
  induction h with
  | nil => intro st hst; cases hst
  | cons step rest ih =>
      intro st hst u hu hk
      rcases List.mem_cons.mp hst with rfl | hst
      · exact step.kd_new hu hk
      · exact ih st hst u hu (step.mem_kd.mpr (.inl hk))

/-- **No step of a run derives a `KU` fact an earlier step of it concluded**: the merge of `KU`
facts (Tamarin's N5↑), for the steps of one run. -/
theorem mergedKU (h : Run registry D B s K dt s' K') : MergedBy GFact.isKU dt := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons step rest ih =>
      refine List.Pairwise.cons (fun b hb f hf hP _ hfa => ?_) ih
      cases f with
      | KU u => exact rest.ku_new b hb u hf (step.mem_ku.mpr (.inr hfa))
      | _ => cases hP

/-- **No step of a run derives a `KD` fact an earlier step of it concluded**: the merge of `KD`
facts (Tamarin's N5↓), for the steps of one run. -/
theorem mergedKD (h : Run registry D B s K dt s' K') : MergedBy GFact.isKD dt := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons step rest ih =>
      refine List.Pairwise.cons (fun b hb f hf hP _ hfa => ?_) ih
      cases f with
      | KD u => exact rest.kd_new b hb u hf (step.mem_kd.mpr (.inr hfa))
      | _ => cases hP

/-- **Where deconstruction comes before construction, no step of a run concludes `KD t` for a
`KU t` that was known before the run or that an earlier step of it concluded.** -/
theorem kd_after_ku (hD : D.kdBeforeKu = true) (h : Run registry D B s K dt s' K') :
    (∀ st ∈ dt, ∀ u, GFact.KD u ∈ st.conclusion → u ∉ K.ku) ∧
      dt.Pairwise fun a b => ∀ u, GFact.KU u ∈ a.conclusion → GFact.KD u ∉ b.conclusion := by
  induction h with
  | nil => exact ⟨fun st hst => (nomatch hst), List.Pairwise.nil⟩
  | cons step rest ih =>
      have hhead : ∀ u, GFact.KD u ∈ _ → u ∉ _ := fun u hu => by
        cases step with
        | ku _ d => exact nomatch d.2.1 _ hu
        | kd _ d _ _ o => rw [GFact.KD.inj (d.2.1 _ hu)]; exact o hD
        | receive _ d _ _ o => rw [GFact.KD.inj (d.2.1 _ hu)]; exact o hD
      refine ⟨fun st hst u hu hk => ?_, List.Pairwise.cons (fun b hb u hua hub => ?_) ih.2⟩
      · rcases List.mem_cons.mp hst with rfl | hst
        · exact hhead u hu hk
        · exact ih.1 st hst u hu (step.mem_ku.mpr (.inl hk))
      · exact ih.1 b hb u hub (step.mem_ku.mpr (.inr hua))

/-- **A step of a run that concludes `KU t` is a `coerce`, or the derivation may build `t`.** -/
theorem kind (h : Run registry D B s K dt s' K') :
    ∀ st ∈ dt, ∀ u, GFact.KU u ∈ st.conclusion →
      st.lawfulRule = AttackerRules.coerce Sig ∨ B u := by
  induction h with
  | nil => intro st hst; cases hst
  | cons step _ ih =>
      intro st hst u hu
      rcases List.mem_cons.mp hst with rfl | hst
      · cases step with
        | ku _ d _ _ _ k => rw [GFact.KU.inj (d.2.1 _ hu)]; exact k
        | kd _ d => exact nomatch d.2.1 _ hu
        | receive _ d => exact nomatch d.2.1 _ hu
      · exact ih st hst u hu

/-- **Pairing, for the steps of a run**: a `coerce` concludes `KU` of no transparent
application. -/
theorem coerce_not_transparent (h : Run registry D B s K dt s' K') :
    ∀ st ∈ dt, st.lawfulRule = AttackerRules.coerce Sig → ∀ u, GFact.KU u ∈ st.conclusion →
      transparentAt D.transparent u = false := by
  induction h with
  | nil => intro st hst; cases hst
  | cons step _ ih =>
      intro st hst hco u hu
      rcases List.mem_cons.mp hst with rfl | hst
      · cases step with
        | ku _ d _ _ p => rw [GFact.KU.inj (d.2.1 _ hu)]; exact p hco
        | kd _ d => exact nomatch d.2.1 _ hu
        | receive _ d => exact nomatch d.2.1 _ hu
      · exact ih st hst hco u hu

/-- **Fresh names, for the steps of a run**: under the fresh-names criterion, a step concludes
no `KD` of a term without a fresh name. -/
theorem freshNames (hD : D.freshNames = true) (h : Run registry D B s K dt s' K') :
    freshNamesCriterion dt := by
  induction h with
  | nil => intro st hst; cases hst
  | cons step _ ih =>
      intro st hst u hu
      rcases List.mem_cons.mp hst with rfl | hst
      · cases step with
        | ku _ d => exact nomatch d.2.1 _ hu
        | kd _ d _ _ _ m => rw [GFact.KD.inj (d.2.1 _ hu)]; exact m hD
        | receive _ d _ _ _ m => rw [GFact.KD.inj (d.2.1 _ hu)]; exact m hD
      · exact ih st hst u hu

/-- **Pairing as the built-in criteria state it**, for data that names the heads' symbols and
arities: no step of a run coerces a transparent application. -/
theorem pairing {heads : List (TransparentHead registry)}
    (hT : D.transparent = heads.map fun h => (h.f, h.arity))
    (h : Run registry D B s K dt s' K') : pairingCriterion registry heads dt := by
  intro st hst hco hd hmem args hlen hku
  have := h.coerce_not_transparent st hst hco _ hku
  have hin : (hd.f, args.length) ∈ heads.map fun h => (h.f, h.arity) :=
    List.mem_map.mpr ⟨hd, hmem, by rw [hlen]⟩
  rw [transparentAt, hT, List.contains_iff_mem.mpr hin] at this
  cases this

end Run

end RunLemmas

end Derivation

/-! ## The trace of a list of witness steps -/

namespace Witness

variable {registry : GRuleRegistry Sig}

theorem traceOfD_append (a b : List (StepD Sig)) :
    traceOfD registry (a ++ b) = traceOfD registry a ++ traceOfD registry b := by
  simp [traceOfD, instances, GRuleRegistry.traceOf, List.filterMap_append]

/-- The trace of a witness whose first step names a rule of the registry. -/
theorem traceOfD_cons {st : StepD Sig} {r : GLawfulProtocolRule Sig}
    (h : registry.rules[st.rule]? = some r) (w : List (StepD Sig)) :
    traceOfD registry (st :: w) = registry.stepOf r st.valuation :: traceOfD registry w := by
  simp [traceOfD, instances, GRuleRegistry.traceOf, h]

end Witness

namespace Derivation

/-! ## The steps, one rule each

Each lemma takes the witness step a lookup of `Derivation.lean` returns, and gives its run: the
step fires from a state that has its premises, and derives its fact. -/

section Steps

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {B : Sig.GTerm → Prop}
  {s : GState Sig} {K : Knowledge Sig}

theorem filterLinear_singleton_of_persistent {f : GFact Sig} (h : f.isPersistent = true) :
    filterLinear ({f} : Multiset (GFact Sig)) = 0 :=
  Multiset.filter_eq_nil.mpr fun a ha => by rw [Multiset.mem_singleton.mp ha]; simp [h]

theorem filterLinear_singleton_of_linear {f : GFact Sig} (h : f.isPersistent = false) :
    filterLinear ({f} : Multiset (GFact Sig)) = {f} :=
  Multiset.filter_eq_self.mpr fun a ha => by rw [Multiset.mem_singleton.mp ha]; exact h

/-- A step whose premises are persistent facts of the state fires there: it consumes nothing,
and leads to the state with its conclusions added. -/
theorem fire_persistent {g : GStep Sig} (hmem : g.lawfulRule ∈ registry.rules)
    (hth : g.theory = registry.theory) (hside : g.sideConditionsHold)
    (hprem : ∀ f ∈ g.premise, f.isPersistent = true ∧ f ∈ s.persistent) :
    filterLinear g.premise = 0 ∧
      GTransition registry s g
        ⟨s.linear + filterLinear g.conclusion, s.persistent ∪ filterPersistent g.conclusion⟩ := by
  have hl : filterLinear g.premise = 0 :=
    Multiset.filter_eq_nil.mpr fun f hf => by simp [(hprem f hf).1]
  refine ⟨hl, GTransition.mk' g s hmem hth hside (fun f hf => ?_) (by cases s; simp [hl]) rfl⟩
  simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
  exact (hprem f hf.1).2

/-- A rule a lookup finds in the registry, as a witness step. -/
theorem lookup_spec {p : GLawfulProtocolRule Sig → Bool} {vals : List Sig.GTerm}
    {st : StepD Sig}
    (h : (registry.rules.findIdx? p).map (fun i => (⟨i, vals⟩ : StepD Sig)) = some st) :
    ∃ i r, st = ⟨i, vals⟩ ∧ registry.rules[i]? = some r ∧ p r = true := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
  exact ⟨i, registry.rules[i], rfl, List.getElem?_eq_getElem hlt, hp⟩

/-- A step with one conclusion that logs only `KU` derives that conclusion. -/
theorem derives_of {r : GLawfulProtocolRule Sig} {ρ : Sig.TermValuation} {f : GFact Sig}
    (hconc : conclusionsOf registry.theory r ρ = [f])
    (hlab : ∀ a ∈ (registry.stepOf r ρ).label, a.isKU = true) :
    (registry.stepOf r ρ).conclusion = {f} ∧ (registry.stepOf r ρ).Derives f := by
  have hc : (registry.stepOf r ρ).conclusion = {f} := by
    show ((conclusionsOf registry.theory r ρ : List (GFact Sig)) : Multiset (GFact Sig)) = {f}
    rw [hconc]
    rfl
  exact ⟨hc, by rw [hc]; exact Multiset.mem_singleton_self f,
    fun g hg => by rw [hc] at hg; exact Multiset.mem_singleton.mp hg, hlab⟩

/-- **A step that derives `KU t` from persistent facts of the state**, as a run. -/
theorem ku_run {st : StepD Sig} {r : GLawfulProtocolRule Sig} {t : Sig.GTerm}
    (hr : registry.rules[st.rule]? = some r)
    (hside : (registry.stepOf r st.valuation).sideConditionsHold)
    (hprem : ∀ f ∈ premisesOf registry.theory r st.valuation,
      f.isPersistent = true ∧ f ∈ s.persistent)
    (hconc : conclusionsOf registry.theory r st.valuation = [GFact.KU t])
    (hlab : ∀ a ∈ (registry.stepOf r st.valuation).label, a.isKU = true)
    (hnew : t ∉ K.ku)
    (hpair : r = AttackerRules.coerce Sig → transparentAt D.transparent t = false)
    (hkind : r = AttackerRules.coerce Sig ∨ B t) :
    ∃ s', Run registry D B s K (traceOfD registry [st]) s' (K.addKU t) ∧
      s'.linear = s.linear := by
  obtain ⟨hl, htr⟩ := fire_persistent (s := s) (g := registry.stepOf r st.valuation)
    (List.mem_of_getElem? hr) rfl hside (fun f hf => hprem f (Multiset.mem_coe.mp hf))
  obtain ⟨hc, hd⟩ := derives_of hconc hlab
  refine ⟨_, by rw [traceOfD_cons hr]; exact .single (.ku htr hd hnew hl hpair hkind), ?_⟩
  show s.linear + filterLinear (registry.stepOf r st.valuation).conclusion = s.linear
  rw [hc, filterLinear_singleton_of_persistent rfl, Multiset.add_zero]

/-- **A step that derives `KD t` from persistent facts of the state**, as a run. -/
theorem kd_run {st : StepD Sig} {r : GLawfulProtocolRule Sig} {t : Sig.GTerm}
    (hr : registry.rules[st.rule]? = some r)
    (hside : (registry.stepOf r st.valuation).sideConditionsHold)
    (hprem : ∀ f ∈ premisesOf registry.theory r st.valuation,
      f.isPersistent = true ∧ f ∈ s.persistent)
    (hconc : conclusionsOf registry.theory r st.valuation = [GFact.KD t])
    (hlab : ∀ a ∈ (registry.stepOf r st.valuation).label, a.isKU = true)
    (hnew : t ∉ K.kd) (hord : D.kdBeforeKu = true → t ∉ K.ku)
    (hnamed : D.freshNames = true → t.freshFree = false) :
    ∃ s', Run registry D B s K (traceOfD registry [st]) s' (K.addKD t) ∧
      s'.linear = s.linear := by
  obtain ⟨hl, htr⟩ := fire_persistent (s := s) (g := registry.stepOf r st.valuation)
    (List.mem_of_getElem? hr) rfl hside (fun f hf => hprem f (Multiset.mem_coe.mp hf))
  obtain ⟨hc, hd⟩ := derives_of hconc hlab
  refine ⟨_, by rw [traceOfD_cons hr]; exact .single (.kd htr hd hnew hl hord hnamed), ?_⟩
  show s.linear + filterLinear (registry.stepOf r st.valuation).conclusion = s.linear
  rw [hc, filterLinear_singleton_of_persistent rfl, Multiset.add_zero]

/-- **A step that receives the output `t`**: it consumes `Out t`, its one premise, which the
state has, and derives `KD t`. -/
theorem receive_run {st : StepD Sig} {r : GLawfulProtocolRule Sig} {t : Sig.GTerm}
    (hr : registry.rules[st.rule]? = some r)
    (hside : (registry.stepOf r st.valuation).sideConditionsHold)
    (hprem : premisesOf registry.theory r st.valuation = [GFact.Out t])
    (hconc : conclusionsOf registry.theory r st.valuation = [GFact.KD t])
    (hlab : ∀ a ∈ (registry.stepOf r st.valuation).label, a.isKU = true)
    (hOut : GFact.Out t ∈ s.linear) (hnew : t ∉ K.kd)
    (hord : D.kdBeforeKu = true → t ∉ K.ku)
    (hnamed : D.freshNames = true → t.freshFree = false) :
    ∃ s', Run registry D B s K (traceOfD registry [st]) s' (K.addKD t) ∧
      s.linear = s'.linear + {GFact.Out t} := by
  have hp : (registry.stepOf r st.valuation).premise = {GFact.Out t} := by
    show ((premisesOf registry.theory r st.valuation : List (GFact Sig)) :
      Multiset (GFact Sig)) = {GFact.Out t}
    rw [hprem]
    rfl
  obtain ⟨hc, hd⟩ := derives_of hconc hlab
  have hsplit : s.linear = s.linear.erase (GFact.Out t) + {GFact.Out t} := by
    rw [Multiset.add_comm, Multiset.singleton_add, Multiset.cons_erase hOut]
  have htr : GTransition registry s (registry.stepOf r st.valuation)
      ⟨s.linear.erase (GFact.Out t) + filterLinear (registry.stepOf r st.valuation).conclusion,
        s.persistent ∪ filterPersistent (registry.stepOf r st.valuation).conclusion⟩ := by
    refine GTransition.mk' _ ⟨s.linear.erase (GFact.Out t), s.persistent⟩
      (List.mem_of_getElem? hr) rfl hside (fun f hf => ?_) ?_ rfl
    · rw [hp] at hf
      simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter,
        Multiset.mem_singleton] at hf
      obtain ⟨rfl, hpers⟩ := hf
      cases hpers
    · show s = ⟨s.linear.erase (GFact.Out t) +
        filterLinear (registry.stepOf r st.valuation).premise, s.persistent⟩
      rw [hp, filterLinear_singleton_of_linear (f := GFact.Out t) rfl, ← hsplit]
  refine ⟨_, by rw [traceOfD_cons hr]; exact .single (.receive htr hd hnew hp hord hnamed),
    ?_⟩
  show s.linear = s.linear.erase (GFact.Out t) +
    filterLinear (registry.stepOf r st.valuation).conclusion + {GFact.Out t}
  rw [hc, filterLinear_singleton_of_persistent rfl, Multiset.add_zero]
  exact hsplit

theorem pub_ne_coerce : AttackerRules.pub Sig ≠ AttackerRules.coerce Sig := by
  intro h
  have := congrArg (·.rule.name) h
  simp [AttackerRules.pub, AttackerRules.coerce] at this

/-- `coerce t`, from a state with `KD t`: derives `KU t`. -/
theorem coerce_run {t : Sig.GTerm} {st : StepD Sig} (hn : registry.theory.normTerm t = t)
    (h : coerceD? registry t = some st) (hKD : GFact.KD t ∈ s.persistent) (hnew : t ∉ K.ku)
    (hnt : transparentAt D.transparent t = false) :
    ∃ s', Run registry D B s K (traceOfD registry [st]) s' (K.addKU t) ∧
      s'.linear = s.linear := by
  obtain ⟨i, r, rfl, hr, hp⟩ := lookup_spec h
  obtain rfl : r = AttackerRules.coerce Sig := of_decide_eq_true hp
  refine ku_run hr (fun c hc => by simp [GRuleRegistry.stepOf, AttackerRules.coerce] at hc)
    (fun f hf => ?_) ?_ (coerce_label_isKU rfl) hnew (fun _ => hnt) (.inl rfl)
  · simp only [premisesOf, AttackerRules.coerce, List.map_cons, List.map_nil,
      List.mem_singleton] at hf
    subst hf
    simpa [evalT_KD, AttackerRules.x, StepD.valuation, hn] using hKD
  · simp [conclusionsOf, AttackerRules.coerce, evalT_KU, AttackerRules.x, StepD.valuation, hn]

/-- `pub c`: derives `KU` of the public name `c`. -/
theorem pub_run (hs : registry.theory.ConstructorStructural) {c : String} {st : StepD Sig}
    (h : pubD? registry c = some st) (hnew : GTerm.const c ∉ K.ku) (hB : B (.const c)) :
    ∃ s', Run registry D B s K (traceOfD registry [st]) s' (K.addKU (.const c)) ∧
      s'.linear = s.linear := by
  obtain ⟨i, r, rfl, hr, hp⟩ := lookup_spec h
  obtain rfl : r = AttackerRules.pub Sig := of_decide_eq_true hp
  refine ku_run hr (fun cond hcond => ?_) (fun f hf => ?_) ?_ (fun a ha => ?_) hnew
    (fun h => absurd h pub_ne_coerce) (.inr hB)
  · simp only [GRuleRegistry.stepOf, AttackerRules.pub, List.mem_singleton] at hcond
    subst hcond
    show (registry.theory.normTerm (GTerm.const c)).IsConst
    rw [hs.const c]
    trivial
  · simp [premisesOf, AttackerRules.pub] at hf
  · simp [conclusionsOf, AttackerRules.pub, evalT_KU, AttackerRules.x, StepD.valuation, hs.const]
  · rw [GStep.label] at ha
    simp only [GRuleRegistry.stepOf, AttackerRules.pub, List.map_cons, List.map_nil,
      Multiset.mem_coe, List.mem_singleton] at ha
    subst ha
    simp [evalT_actKU, GAction.isKU]

/-- `ku_f(args)` at a well-formed application of a constructor, from a state with `KU` of each
argument: derives `KU f(args)`. -/
theorem kuApply_run (hs : registry.theory.ConstructorStructural) {f : Sig.FunSym}
    {args : List Sig.GTerm} {st : StepD Sig} (h : kuD? registry f args = some st)
    (hco : (GTerm.func f args).constructorOnly = true)
    (hwf : (GTerm.func f args).wellFormed = true)
    (hargs : ∀ a ∈ args, GFact.KU a ∈ s.persistent) (hnew : GTerm.func f args ∉ K.ku)
    (hB : B (.func f args)) :
    ∃ s', Run registry D B s K (traceOfD registry [st]) s' (K.addKU (.func f args)) ∧
      s'.linear = s.linear := by
  obtain ⟨i, r, rfl, hr, hp⟩ := lookup_spec h
  have hrule : r.rule = AttackerRules.kuApplyRule Sig f := of_decide_eq_true hp
  have hlen : args.length = Sig.funArity f := by
    rw [GTerm.wellFormed_func, Bool.and_eq_true, beq_iff_eq] at hwf
    exact hwf.1
  have hcoa : ∀ a ∈ args, a.constructorOnly = true := by
    rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
    exact hco.2
  have hnorm : ∀ t : Sig.GTerm, t.constructorOnly = true → registry.theory.normTerm t = t :=
    GTheory.ConstructorStructural.normTerm_id _ hs
  have hne : r ≠ AttackerRules.coerce Sig := by
    intro heq
    have := congrArg (·.rule.conclusions) heq
    simp only [hrule, AttackerRules.kuApplyRule, AttackerRules.coerce, List.cons.injEq,
      and_true] at this
    cases this
  refine ku_run hr (fun c hc => ?_) (fun F hF => ?_) ?_ (fun a ha => ?_) hnew
    (fun h => absurd h hne) (.inr hB)
  · simp [GRuleRegistry.stepOf, hrule, AttackerRules.kuApplyRule] at hc
  · rw [premisesOf, hrule] at hF
    simp only [AttackerRules.kuApplyRule, List.map_map, List.mem_map, List.mem_range] at hF
    obtain ⟨k, hk, rfl⟩ := hF
    have hk' : k < args.length := by omega
    simp only [Function.comp_def, evalT_KU, GTermPattern.eval_metaVar, StepD.valuation,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    rw [hnorm _ (hcoa _ (List.getElem_mem hk'))]
    exact ⟨rfl, hargs _ (List.getElem_mem hk')⟩
  · rw [conclusionsOf, hrule]
    simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, evalT_KU,
      GTermPattern.eval_func, List.cons.injEq, GFact.KU.injEq, and_true]
    have hev : ((List.range (Sig.funArity f)).map fun i => GTermPattern.metaVar ⟨i⟩).map
        (GTermPattern.eval · (argVal args)) = args := by
      rw [← hlen]
      exact argPats_eval args
    have hval : (⟨i, args⟩ : StepD Sig).valuation = argVal args := rfl
    rw [hval, hev, hnorm _ hco]
  · rw [GStep.label] at ha
    simp only [GRuleRegistry.stepOf, hrule, AttackerRules.kuApplyRule, List.map_cons,
      List.map_nil, Multiset.mem_coe, List.mem_singleton] at ha
    subst ha
    simp [evalT_actKU, GAction.isKU]

/-- The `i`-th projection of `f(whole)`, from a state with `KD f(whole)`: derives `KD` of the
`i`-th component. -/
theorem proj_run (hs : registry.theory.ConstructorStructural) {f : Sig.FunSym} {i : Nat}
    {whole : List Sig.GTerm} {a : Sig.GTerm} {st : StepD Sig}
    (h : projD? registry f i whole = some st)
    (hco : (GTerm.func f whole).constructorOnly = true) (ha : whole[i]? = some a)
    (hKD : GFact.KD (.func f whole) ∈ s.persistent) (hnew : a ∉ K.kd)
    (hord : D.kdBeforeKu = true → a ∉ K.ku)
    (hnamed : D.freshNames = true → a.freshFree = false) :
    ∃ s', Run registry D B s K (traceOfD registry [st]) s' (K.addKD a) ∧
      s'.linear = s.linear := by
  obtain ⟨j, r, rfl, hr, hp⟩ := lookup_spec h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hp
  obtain ⟨⟨⟨hprem, hconc⟩, hact⟩, hside⟩ := hp
  have hnorm : ∀ t : Sig.GTerm, t.constructorOnly = true → registry.theory.normTerm t = t :=
    GTheory.ConstructorStructural.normTerm_id _ hs
  have hcoa : a.constructorOnly = true := by
    rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
    exact hco.2 a (List.mem_of_getElem? ha)
  have hval : (⟨j, whole⟩ : StepD Sig).valuation = argVal whole := rfl
  refine kd_run hr (fun c hc => ?_) (fun F hF => ?_) ?_ (fun x hx => ?_) hnew hord hnamed
  · simp [GRuleRegistry.stepOf, hside] at hc
  · rw [premisesOf, hprem] at hF
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hF
    subst hF
    rw [evalT_KD, GTermPattern.eval_func, hval, argPats_eval whole, hnorm _ hco]
    exact ⟨rfl, hKD⟩
  · rw [conclusionsOf, hconc]
    simp only [List.map_cons, List.map_nil, evalT_KD, GTermPattern.eval_metaVar, hval, argVal,
      List.getD_eq_getElem?_getD, ha, Option.getD_some, hnorm _ hcoa]
  · rw [GStep.label] at hx
    simp [GRuleRegistry.stepOf, hact] at hx

/-- `irecv o`, from a state with the output `Out o`: consumes it, and derives `KD o`. -/
theorem irecv_run {o : Sig.GTerm} {st : StepD Sig} (hn : registry.theory.normTerm o = o)
    (h : irecvD? registry o = some st) (hOut : GFact.Out o ∈ s.linear) (hnew : o ∉ K.kd)
    (hord : D.kdBeforeKu = true → o ∉ K.ku)
    (hnamed : D.freshNames = true → o.freshFree = false) :
    ∃ s', Run registry D B s K (traceOfD registry [st]) s' (K.addKD o) ∧
      s.linear = s'.linear + {GFact.Out o} := by
  obtain ⟨i, r, rfl, hr, hp⟩ := lookup_spec h
  obtain rfl : r = AttackerRules.irecv Sig := of_decide_eq_true hp
  refine receive_run hr (fun c hc => by simp [GRuleRegistry.stepOf, AttackerRules.irecv] at hc)
    ?_ ?_ (fun a ha => ?_) hOut hnew hord hnamed
  · simp [premisesOf, AttackerRules.irecv, evalT_Out, AttackerRules.x, StepD.valuation, hn]
  · simp [conclusionsOf, AttackerRules.irecv, evalT_KD, AttackerRules.x, StepD.valuation, hn]
  · rw [GStep.label] at ha
    simp [GRuleRegistry.stepOf, AttackerRules.irecv] at ha

/-- What a deconstruction step of a path selects: an argument of the term it deconstructs. -/
theorem deconD?_arg {avail : List (GFact Sig)} {r i : Nat} {cur next : Sig.GTerm}
    {st : StepD Sig} (h : deconD? registry avail r i cur = some (st, next)) :
    ∃ g args, cur = .func g args ∧ next ∈ args := by
  unfold deconD? at h
  split at h
  · rename_i rule g args _
    split at h
    · rename_i carrier nxt _ hnext
      split at h
      · simp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨g, args, rfl, h.2 ▸ List.mem_of_getElem? hnext⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- **A deconstruction step of a path**, from a state with `KD cur` and the keys: derives `KD`
of the argument it selects.  The step is the one `deconD?` checked at the instance. -/
theorem decon_run {avail : List (GFact Sig)} {r i : Nat} {cur next : Sig.GTerm}
    {st : StepD Sig} (h : deconD? registry avail r i cur = some (st, next))
    (hKD : GFact.KD cur ∈ s.persistent)
    (havail : ∀ P ∈ avail, P.isPersistent = true ∧ P ∈ s.persistent) (hnew : next ∉ K.kd)
    (hord : D.kdBeforeKu = true → next ∉ K.ku)
    (hnamed : D.freshNames = true → next.freshFree = false) :
    ∃ s', Run registry D B s K (traceOfD registry [st]) s' (K.addKD next) ∧
      s'.linear = s.linear := by
  unfold deconD? at h
  split at h
  · rename_i rule g args hrule
    split at h
    · rename_i carrier nxt _ hnext
      split at h
      · rename_i σ _
        simp only at h
        split at h
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq,
            Bool.or_eq_true] at hcond
          obtain ⟨⟨⟨hact, hside⟩, hconc⟩, hprem⟩ := hcond
          refine kd_run (st := ⟨r, valsOf σ⟩) hrule
            (fun c hc => (condB_iff _ _ c).mp (hside c hc)) (fun P hP => ?_) hconc
            (fun a ha => ?_) hnew hord hnamed
          · rcases hprem P hP with rfl | hin
            · exact ⟨rfl, hKD⟩
            · exact havail P (List.contains_iff_mem.mp hin)
          · rw [GStep.label] at ha
            simp [GRuleRegistry.stepOf, hact] at ha
        · cases h
      · cases h
    · cases h
  · cases h

end Steps

/-! ## `KU` from public names -/

section Public

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {B : Sig.GTerm → Prop}

/-- **The construction from public names runs**, for a well-formed term without fresh names
built from constructors: it ends with `KU t` known, consumes nothing, and makes known only `KU`
of terms no larger than `t`. -/
theorem publicKU_run (hs : registry.theory.ConstructorStructural)
    (hB : ∀ u : Sig.GTerm, u.freshFree = true → B u) :
    ∀ (t : Sig.GTerm), t.freshFree = true → t.constructorOnly = true → t.wellFormed = true →
      ∀ (K K' : Knowledge Sig) (steps : List (StepD Sig)) (s : GState Sig), K.Agrees s →
        publicKU registry t K = some (steps, K') →
        ∃ s', Run registry D B s K (traceOfD registry steps) s' K' ∧ s'.linear = s.linear ∧
          t ∈ K'.ku ∧ ∀ u ∈ K'.ku, u ∈ K.ku ∨ sizeOf u ≤ sizeOf t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro hf; simp [GTerm.freshFree] at hf
  | const c =>
      intro hff _ _ K K' steps s _ h
      rw [publicKU] at h
      split at h
      · rename_i hk
        cases h
        exact ⟨s, .nil _ _, rfl, List.contains_iff_mem.mp hk, fun u hu => .inl hu⟩
      · rename_i hk
        obtain ⟨st, hst, heq⟩ := Option.map_eq_some_iff.mp h
        cases heq
        obtain ⟨s', hrun, hlin⟩ := pub_run (D := D) (B := B) (s := s) hs hst
          (fun hin => hk (List.contains_iff_mem.mpr hin)) (hB _ hff)
        refine ⟨s', hrun, hlin, List.mem_cons_self .., fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inr le_rfl
        · exact .inl hu
  | func f args ih =>
      intro hff hco hwf K K' steps s hag h
      have hffa : ∀ a ∈ args, a.freshFree = true := by
        rw [GTerm.freshFree_func, List.all_eq_true] at hff
        exact hff
      have hcoa : ∀ a ∈ args, a.constructorOnly = true := by
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        exact hco.2
      have hwfa : ∀ a ∈ args, a.wellFormed = true := by
        rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true] at hwf
        exact hwf.2
      -- the arguments' constructions
      have key : ∀ as : List Sig.GTerm, (∀ a ∈ as, a ∈ args) →
          ∀ (K K' : Knowledge Sig) (steps : List (StepD Sig)) (s : GState Sig), K.Agrees s →
            publicKUArgs registry as K = some (steps, K') →
            ∃ s', Run registry D B s K (traceOfD registry steps) s' K' ∧
              s'.linear = s.linear ∧ (∀ a ∈ as, a ∈ K'.ku) ∧
              ∀ u ∈ K'.ku, u ∈ K.ku ∨ ∃ a ∈ as, sizeOf u ≤ sizeOf a := by
        intro as
        induction as with
        | nil =>
            intro _ K K' steps s _ h
            rw [publicKUArgs] at h
            cases h
            exact ⟨s, .nil _ _, rfl, fun a ha => (nomatch ha), fun u hu => .inl hu⟩
        | cons a as iha =>
            intro hsub K K' steps s hag h
            rw [publicKUArgs] at h
            split at h
            · rename_i steps₁ K₁ h₁
              split at h
              · rename_i steps₂ K₂ h₂
                cases h
                have ha := hsub a (List.mem_cons_self ..)
                obtain ⟨t₁, r₁, l₁, m₁, z₁⟩ :=
                  ih a ha (hffa a ha) (hcoa a ha) (hwfa a ha) K K₁ steps₁ s hag h₁
                obtain ⟨t₂, r₂, l₂, m₂, z₂⟩ :=
                  iha (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) K₁ _ steps₂ t₁
                    (r₁.agrees hag) h₂
                refine ⟨t₂, by rw [traceOfD_append]; exact r₁.append r₂, l₂.trans l₁, ?_, ?_⟩
                · intro b hb
                  rcases List.mem_cons.mp hb with rfl | hb
                  · exact r₂.ku_subset m₁
                  · exact m₂ b hb
                · intro u hu
                  rcases z₂ u hu with h | ⟨b, hb, hle⟩
                  · rcases z₁ u h with h | hle
                    · exact .inl h
                    · exact .inr ⟨a, List.mem_cons_self .., hle⟩
                  · exact .inr ⟨b, List.mem_cons_of_mem _ hb, hle⟩
              · cases h
            · cases h
      rw [publicKU] at h
      split at h
      · rename_i hk
        cases h
        exact ⟨s, .nil _ _, rfl, List.contains_iff_mem.mp hk, fun u hu => .inl hu⟩
      · rename_i hk
        split at h
        · rename_i steps₁ K₁ h₁
          obtain ⟨st, hst, heq⟩ := Option.map_eq_some_iff.mp h
          cases heq
          obtain ⟨s₁, r₁, l₁, m₁, z₁⟩ := key args (fun _ h => h) K K₁ steps₁ s hag h₁
          have hnew : GTerm.func f args ∉ K₁.ku := by
            intro hin
            rcases z₁ _ hin with h | ⟨a, ha, hle⟩
            · exact hk (List.contains_iff_mem.mpr h)
            · have := GTerm.sizeOf_lt_of_mem (f := f) ha
              omega
          obtain ⟨s₂, r₂, l₂⟩ := kuApply_run (D := D) (B := B) (s := s₁) hs hst hco hwf
            (fun a ha => (r₁.agrees hag).1 a (m₁ a ha)) hnew (hB _ hff)
          refine ⟨s₂, by rw [traceOfD_append]; exact r₁.append r₂, l₂.trans l₁,
            List.mem_cons_self .., fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu
          · exact .inr le_rfl
          · rcases z₁ u hu with h | ⟨a, ha, hle⟩
            · exact .inl h
            · exact .inr (le_of_lt (lt_of_le_of_lt hle (GTerm.sizeOf_lt_of_mem ha)))
        · cases h

end Public

/-! ## The lift -/

section Lift

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {B : Sig.GTerm → Prop}

/-- The lift of a term that is no transparent application and has a fresh name: a `coerce`. -/
private theorem lift_coerce (hs : registry.theory.ConstructorStructural) {t : Sig.GTerm}
    (hco : t.constructorOnly = true) {K K' : Knowledge Sig} {steps : List (StepD Sig)}
    {s : GState Sig} (hk : t ∉ K.ku) (hKD : GFact.KD t ∈ s.persistent)
    (hnt : transparentAt D.transparent t = false)
    (h : Option.map (fun st => ([st], K.addKU t)) (coerceD? registry t) = some (steps, K')) :
    ∃ s', Run registry D B s K (traceOfD registry steps) s' K' ∧ s'.linear = s.linear ∧
      t ∈ K'.ku ∧ ∀ u ∈ K'.ku, u ∈ K.ku ∨ sizeOf u ≤ sizeOf t := by
  obtain ⟨st, hst, heq⟩ := Option.map_eq_some_iff.mp h
  cases heq
  obtain ⟨s', hrun, hlin⟩ := coerce_run (D := D) (B := B)
    (GTheory.ConstructorStructural.normTerm_id _ hs t hco) hst hKD hk hnt
  refine ⟨s', hrun, hlin, List.mem_cons_self .., fun u hu => ?_⟩
  rcases List.mem_cons.mp hu with rfl | hu
  · exact .inr le_rfl
  · exact .inl hu

/-- The lift of a term that is no transparent application: nothing if its `KU` is known, the
construction from public names if it has no fresh name, a `coerce` otherwise. -/
private theorem lift_plain (hs : registry.theory.ConstructorStructural)
    (hB : ∀ u : Sig.GTerm, u.freshFree = true → B u) {t : Sig.GTerm}
    (hco : t.constructorOnly = true) (hwf : t.wellFormed = true) {K K' : Knowledge Sig}
    {steps : List (StepD Sig)} {s : GState Sig} (hag : K.Agrees s)
    (hsup : t ∈ K.ku ∨ GFact.KD t ∈ s.persistent ∨ t.freshFree = true)
    (hnt : transparentAt D.transparent t = false)
    (h : (if K.ku.contains t = true then some ([], K)
          else if t.freshFree = true then publicKU registry t K
          else Option.map (fun st => ([st], K.addKU t)) (coerceD? registry t)) =
        some (steps, K')) :
    ∃ s', Run registry D B s K (traceOfD registry steps) s' K' ∧ s'.linear = s.linear ∧
      t ∈ K'.ku ∧ ∀ u ∈ K'.ku, u ∈ K.ku ∨ sizeOf u ≤ sizeOf t := by
  split at h
  · rename_i hk
    cases h
    exact ⟨s, .nil _ _, rfl, List.contains_iff_mem.mp hk, fun u hu => .inl hu⟩
  · rename_i hk
    split at h
    · rename_i hff
      exact publicKU_run hs hB t hff hco hwf K K' steps s hag h
    · rename_i hff
      refine lift_coerce hs hco (fun hin => hk (List.contains_iff_mem.mpr hin)) ?_ hnt h
      rcases hsup with h | h | h
      · exact absurd (List.contains_iff_mem.mpr h) hk
      · exact h
      · exact absurd h hff

/-- **The lift runs**, for a well-formed term built from constructors, from a state that has
`KD t`, unless `KU t` is known or `t` has no fresh name.  It ends with `KU t` known, consumes
nothing, and makes known only `KU` of terms no larger than `t`.

A transparent application is taken apart and rebuilt: a component is projected unless its `KU`
or its `KD` is known or it has no fresh name, and then lifted in turn, so a fresh name inside a
pair is projected and coerced, and a public component is built from public names. -/
theorem liftKU_run (hs : registry.theory.ConstructorStructural)
    (hB₁ : ∀ u : Sig.GTerm, u.freshFree = true → B u)
    (hB₂ : ∀ u : Sig.GTerm, transparentAt D.transparent u = true → B u) :
    ∀ (t : Sig.GTerm), t.constructorOnly = true → t.wellFormed = true →
      ∀ (K K' : Knowledge Sig) (steps : List (StepD Sig)) (s : GState Sig), K.Agrees s →
        (t ∈ K.ku ∨ GFact.KD t ∈ s.persistent ∨ t.freshFree = true) →
        liftKU registry D.transparent t K = some (steps, K') →
        ∃ s', Run registry D B s K (traceOfD registry steps) s' K' ∧ s'.linear = s.linear ∧
          t ∈ K'.ku ∧ ∀ u ∈ K'.ku, u ∈ K.ku ∨ sizeOf u ≤ sizeOf t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro hco hwf K K' steps s hag hsup h
      rw [liftKU.eq_2 _ _ _ _ (by intro _ _ h; cases h)] at h
      exact lift_plain hs hB₁ hco hwf hag hsup rfl h
  | const c =>
      intro hco hwf K K' steps s hag hsup h
      rw [liftKU.eq_2 _ _ _ _ (by intro _ _ h; cases h)] at h
      exact lift_plain hs hB₁ hco hwf hag hsup rfl h
  | func f args ih =>
      intro hco hwf K K' steps s hag hsup h
      have hcoa : ∀ a ∈ args, a.constructorOnly = true := by
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        exact hco.2
      have hwfa : ∀ a ∈ args, a.wellFormed = true := by
        rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true] at hwf
        exact hwf.2
      rw [liftKU] at h
      split at h
      · rename_i hk
        cases h
        exact ⟨s, .nil _ _, rfl, List.contains_iff_mem.mp hk, fun u hu => .inl hu⟩
      · rename_i hk
        split at h
        · rename_i hff
          exact publicKU_run hs hB₁ _ hff hco hwf K K' steps s hag h
        · rename_i hff
          have hKD : GFact.KD (.func f args) ∈ s.persistent := by
            rcases hsup with h | h | h
            · exact absurd (List.contains_iff_mem.mpr h) hk
            · exact h
            · exact absurd h hff
          split at h
          · -- a transparent application: the components, then `ku_f`
            rename_i htr
            -- the components' projections and lifts
            have key : ∀ (as : List Sig.GTerm) (i : Nat), as = args.drop i →
                ∀ (K K' : Knowledge Sig) (steps : List (StepD Sig)) (s : GState Sig),
                  K.Agrees s → GFact.KD (.func f args) ∈ s.persistent →
                  liftArgs registry D.transparent f args i as K = some (steps, K') →
                  ∃ s', Run registry D B s K (traceOfD registry steps) s' K' ∧
                    s'.linear = s.linear ∧ (∀ a ∈ as, a ∈ K'.ku) ∧
                    ∀ u ∈ K'.ku, u ∈ K.ku ∨ ∃ a ∈ as, sizeOf u ≤ sizeOf a := by
              intro as
              induction as with
              | nil =>
                  intro i _ K K' steps s _ _ h
                  rw [liftArgs] at h
                  cases h
                  exact ⟨s, .nil _ _, rfl, fun a ha => (nomatch ha), fun u hu => .inl hu⟩
              | cons a as iha =>
                  intro i hdrop K K' steps s hag hKDs h
                  have hi : i < args.length := by
                    by_contra hge
                    rw [List.drop_eq_nil_of_le (by omega)] at hdrop
                    cases hdrop
                  rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at hdrop
                  obtain ⟨rfl, hrest⟩ := hdrop
                  have hamem : args[i] ∈ args := List.getElem_mem hi
                  rw [liftArgs] at h
                  split at h
                  · rename_i steps₁ K₁ hproj
                    split at h
                    · rename_i steps₂ K₂ h₂
                      split at h
                      · rename_i steps₃ K₃ h₃
                        cases h
                        -- the projection, unless the component needs none
                        obtain ⟨s₁, r₁, l₁, hsup₁, hku₁⟩ : ∃ s₁,
                            Run registry D B s K (traceOfD registry steps₁) s₁ K₁ ∧
                              s₁.linear = s.linear ∧
                              (args[i] ∈ K₁.ku ∨ GFact.KD args[i] ∈ s₁.persistent ∨
                                args[i].freshFree = true) ∧ K₁.ku = K.ku := by
                          split at hproj
                          · rename_i hc
                            cases hproj
                            refine ⟨s, .nil _ _, rfl, ?_, rfl⟩
                            simp only [Bool.or_eq_true] at hc
                            rcases hc with (hc | hc) | hc
                            · exact .inl (List.contains_iff_mem.mp hc)
                            · exact .inr (.inr hc)
                            · exact .inr (.inl (hag.2 _ (List.contains_iff_mem.mp hc)))
                          · rename_i hc
                            simp only [Bool.or_eq_true, not_or] at hc
                            obtain ⟨⟨hc₁, hc₂⟩, hc₃⟩ := hc
                            obtain ⟨st, hst, heq⟩ := Option.map_eq_some_iff.mp hproj
                            cases heq
                            obtain ⟨s₁, r₁, l₁⟩ := proj_run (D := D) (B := B) (s := s) hs hst hco
                              (List.getElem?_eq_getElem hi) hKDs
                              (fun hin => hc₃ (List.contains_iff_mem.mpr hin))
                              (fun _ hin => hc₁ (List.contains_iff_mem.mpr hin))
                              (fun _ => by simpa using hc₂)
                            exact ⟨s₁, r₁, l₁,
                              .inr (.inl ((r₁.agrees hag).2 _ (List.mem_cons_self ..))), rfl⟩
                        obtain ⟨s₂, r₂, l₂, m₂, z₂⟩ := ih _ hamem (hcoa _ hamem) (hwfa _ hamem)
                          K₁ K₂ steps₂ s₁ (r₁.agrees hag) hsup₁ h₂
                        obtain ⟨s₃, r₃, l₃, m₃, z₃⟩ := iha (i + 1) hrest K₂ _ steps₃ s₂
                          (r₂.agrees (r₁.agrees hag))
                          (r₂.persistent_subset (r₁.persistent_subset hKDs)) h₃
                        refine ⟨s₃, by
                            rw [traceOfD_append, traceOfD_append]
                            exact (r₁.append r₂).append r₃,
                          l₃.trans (l₂.trans l₁), ?_, ?_⟩
                        · intro b hb
                          rcases List.mem_cons.mp hb with rfl | hb
                          · exact r₃.ku_subset m₂
                          · exact m₃ b hb
                        · intro u hu
                          rcases z₃ u hu with h | ⟨b, hb, hle⟩
                          · rcases z₂ u h with h | hle
                            · exact .inl (hku₁ ▸ h)
                            · exact .inr ⟨_, List.mem_cons_self .., hle⟩
                          · exact .inr ⟨b, List.mem_cons_of_mem _ hb, hle⟩
                      · cases h
                    · cases h
                  · cases h
            split at h
            · rename_i steps₁ K₁ h₁
              obtain ⟨st, hst, heq⟩ := Option.map_eq_some_iff.mp h
              cases heq
              obtain ⟨s₁, r₁, l₁, m₁, z₁⟩ := key args 0 (by simp) K K₁ steps₁ s hag hKD h₁
              have hnew : GTerm.func f args ∉ K₁.ku := by
                intro hin
                rcases z₁ _ hin with h | ⟨a, ha, hle⟩
                · exact hk (List.contains_iff_mem.mpr h)
                · have := GTerm.sizeOf_lt_of_mem (f := f) ha
                  omega
              obtain ⟨s₂, r₂, l₂⟩ := kuApply_run (D := D) (B := B) (s := s₁) hs hst hco hwf
                (fun a ha => (r₁.agrees hag).1 a (m₁ a ha)) hnew
                (hB₂ _ (by simpa [transparentAt] using htr))
              refine ⟨s₂, by rw [traceOfD_append]; exact r₁.append r₂, l₂.trans l₁,
                List.mem_cons_self .., fun u hu => ?_⟩
              rcases List.mem_cons.mp hu with rfl | hu
              · exact .inr le_rfl
              · rcases z₁ u hu with h | ⟨a, ha, hle⟩
                · exact .inl h
                · exact .inr (le_of_lt (lt_of_le_of_lt hle (GTerm.sizeOf_lt_of_mem ha)))
            · cases h
          · -- any other application: a `coerce`
            rename_i htr
            exact lift_coerce hs hco (fun hin => hk (List.contains_iff_mem.mpr hin)) hKD
              (by simpa [transparentAt] using htr) h

end Lift

/-! ## The extraction -/

section Extract

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {B : Sig.GTerm → Prop}
  {avail : List (GFact Sig)}

/-- **A chain of deconstruction steps** from `KD cur`: each step takes `KD` of the term before
it to `KD` of the term it comes with, an argument of that term. -/
inductive Chain (registry : GRuleRegistry Sig) (avail : List (GFact Sig)) :
    Sig.GTerm → List (StepD Sig × Sig.GTerm) → Prop
  | nil (cur : Sig.GTerm) : Chain registry avail cur []
  | cons {cur next : Sig.GTerm} {st : StepD Sig} {rest : List (StepD Sig × Sig.GTerm)}
      {r i : Nat} (step : deconD? registry avail r i cur = some (st, next))
      (tail : Chain registry avail next rest) : Chain registry avail cur ((st, next) :: rest)

/-- The steps of a path are a chain. -/
theorem chain?_spec : ∀ (path : List (Nat × Nat)) (cur : Sig.GTerm)
    (steps : List (StepD Sig × Sig.GTerm)),
    chain? registry avail cur path = some steps → Chain registry avail cur steps
  | [], cur, steps, h => by
      rw [chain?] at h
      cases h
      exact .nil _
  | (r, i) :: rest, cur, steps, h => by
      rw [chain?] at h
      split at h
      · rename_i st next hd
        obtain ⟨tl, htl, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .cons hd (chain?_spec rest next tl htl)
      · cases h

namespace Chain

variable {cur : Sig.GTerm} {l : List (StepD Sig × Sig.GTerm)}

/-- Every position of a chain is smaller than the term it starts from. -/
theorem sizeOf_lt (h : Chain registry avail cur l) : ∀ y ∈ l, sizeOf y.2 < sizeOf cur := by
  induction h with
  | nil => intro y hy; cases hy
  | cons step _ ih =>
      obtain ⟨g, args, rfl, hmem⟩ := deconD?_arg step
      have hlt := GTerm.sizeOf_lt_of_mem (f := g) hmem
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hlt
      · exact lt_trans (ih y hy) hlt

/-- Every position of a chain is a subterm of the term it starts from. -/
theorem subterm (h : Chain registry avail cur l) : ∀ y ∈ l, y.2.IsSubterm cur := by
  induction h with
  | nil => intro y hy; cases hy
  | cons step _ ih =>
      obtain ⟨g, args, rfl, hmem⟩ := deconD?_arg step
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact GTerm.IsSubterm.of_mem hmem
      · exact (ih y hy).trans (GTerm.IsSubterm.of_mem hmem)

/-- What follows a position of a chain is a chain from that position. -/
theorem suffix {x : StepD Sig × Sig.GTerm} {rest : List (StepD Sig × Sig.GTerm)} :
    ∀ (pre : List (StepD Sig × Sig.GTerm)) {cur : Sig.GTerm},
      Chain registry avail cur (pre ++ x :: rest) → Chain registry avail x.2 rest
  | [], _, h => by
      rw [List.nil_append] at h
      cases h with
      | cons _ tail => exact tail
  | _ :: pre, _, h => by
      rw [List.cons_append] at h
      cases h with
      | cons _ tail => exact suffix pre tail

end Chain

/-- What follows a position of an extraction, the receipt of `o` and then a chain from `o`, is a
chain from that position. -/
theorem chain_after {st0 : StepD Sig} {o : Sig.GTerm}
    {steps l₁ l₂ : List (StepD Sig × Sig.GTerm)} {y : StepD Sig × Sig.GTerm}
    (hc : Chain registry avail o steps) (heq : (st0, o) :: steps = l₁ ++ y :: l₂) :
    Chain registry avail y.2 l₂ := by
  cases l₁ with
  | nil =>
      rw [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact hc
  | cons z l₁ =>
      rw [List.cons_append, List.cons.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      exact Chain.suffix l₁ hc

/-- The last element of `l₁ ++ y :: l₂` is `y`, or in `l₂`. -/
theorem getLast?_append_cons {α : Type} {l₁ l₂ : List α} {y z : α}
    (h : (l₁ ++ y :: l₂).getLast? = some z) : z = y ∨ z ∈ l₂ := by
  rw [List.getLast?_append, List.getLast?_cons, Option.some_or] at h
  cases hl : l₂.getLast? with
  | none =>
      rw [hl] at h
      exact .inl (Option.some.inj h).symm
  | some w =>
      rw [hl] at h
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
      exact .inr (by rw [← Option.some.inj h]; simp)

/-- **Where an extraction resumes**: at the start, when no position's `KD` is known; else after
the deepest position whose `KD` is known. -/
theorem resume_spec (K : Knowledge Sig) : ∀ l : List (StepD Sig × Sig.GTerm),
    (resume K l = l ∧ ∀ y ∈ l, y.2 ∉ K.kd) ∨
      ∃ pre x, l = pre ++ x :: resume K l ∧ x.2 ∈ K.kd ∧ ∀ y ∈ resume K l, y.2 ∉ K.kd
  | [] => .inl ⟨rfl, fun _ h => (nomatch h)⟩
  | x :: xs => by
      rw [resume]
      split
      · rename_i hany
        rcases resume_spec K xs with ⟨-, hall⟩ | ⟨pre, y, heq, hy, hall⟩
        · obtain ⟨y, hy, hk⟩ := List.any_eq_true.mp hany
          exact absurd (List.contains_iff_mem.mp hk) (hall y hy)
        · exact .inr ⟨x :: pre, y, by rw [List.cons_append, ← heq], hy, hall⟩
      · rename_i hany
        have hall : ∀ y ∈ xs, y.2 ∉ K.kd := fun y hy hin =>
          hany (List.any_eq_true.mpr ⟨y, hy, List.contains_iff_mem.mpr hin⟩)
        split
        · rename_i hk
          exact .inr ⟨[], x, rfl, List.contains_iff_mem.mp hk, hall⟩
        · rename_i hk
          refine .inl ⟨rfl, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact fun hin => hk (List.contains_iff_mem.mpr hin)
          · exact hall y hy

/-- **The steps of a chain run**, from a state with `KD` of the term the chain starts from and
the keys, when no position's `KD` is known: each position's `KD` is known after them, they
consume nothing, and make no `KU` known. -/
theorem emit_run : ∀ (l : List (StepD Sig × Sig.GTerm)) (cur : Sig.GTerm)
    (K K' : Knowledge Sig) (steps : List (StepD Sig)) (s : GState Sig),
    Chain registry avail cur l → GFact.KD cur ∈ s.persistent → K.Agrees s →
    (∀ P ∈ avail, P.isPersistent = true ∧ P ∈ s.persistent) → (∀ y ∈ l, y.2 ∉ K.kd) →
    (D.freshNames = true → ∀ y ∈ l, y.2.freshFree = false) →
    emit D.kdBeforeKu l K = some (steps, K') →
    ∃ s', Run registry D B s K (traceOfD registry steps) s' K' ∧ s'.linear = s.linear ∧
      (∀ y ∈ l, y.2 ∈ K'.kd) ∧ K'.ku = K.ku
  | [], _, K, K', steps, s, _, _, _, _, _, _, h => by
      rw [emit] at h
      cases h
      exact ⟨s, .nil _ _, rfl, fun y hy => (nomatch hy), rfl⟩
  | (st, u) :: rest, cur, K, K', steps, s, hc, hKD, hag, havail, hnew, hnamed, h => by
      cases hc with
      | cons step tail =>
        rw [emit] at h
        split at h
        · cases h
        · rename_i hcond
          split at h
          · rename_i steps₂ K₂ hemit
            cases h
            obtain ⟨s₁, r₁, l₁⟩ := decon_run (D := D) (B := B) (s := s) step hKD havail
              (hnew _ (List.mem_cons_self ..))
              (fun hD hin => hcond (by rw [hD, List.contains_iff_mem.mpr hin]; rfl))
              (fun hD => hnamed hD _ (List.mem_cons_self ..))
            obtain ⟨s₂, r₂, l₂, m₂, k₂⟩ := emit_run rest u (K.addKD u) _ steps₂ s₁ tail
              ((r₁.agrees hag).2 _ (List.mem_cons_self ..)) (r₁.agrees hag)
              (fun P hP => ⟨(havail P hP).1, r₁.persistent_subset (havail P hP).2⟩)
              (fun y hy hin => by
                rcases List.mem_cons.mp hin with heq | hin
                · have := tail.sizeOf_lt y hy
                  rw [heq] at this
                  exact lt_irrefl _ this
                · exact hnew y (List.mem_cons_of_mem _ hy) hin)
              (fun hD y hy => hnamed hD y (List.mem_cons_of_mem _ hy)) hemit
            refine ⟨s₂, by
                rw [show st :: steps₂ = [st] ++ steps₂ from rfl, traceOfD_append]
                exact r₁.append r₂,
              l₂.trans l₁, fun y hy => ?_, k₂⟩
            rcases List.mem_cons.mp hy with rfl | hy
            · exact r₂.kd_subset (List.mem_cons_self ..)
            · exact m₂ y hy
          · cases h

/-- **The extraction runs**, from a state that has the output, or in which the output's `KD` is
known, and that has the keys: it ends with `KD` of the target known, makes no `KU` known, and
consumes nothing but the output, once, when it receives it. -/
theorem extractKD_run {o target : Sig.GTerm} {path : List (Nat × Nat)} {K K' : Knowledge Sig}
    {steps : List (StepD Sig)} {s : GState Sig} (hag : K.Agrees s)
    (hno : registry.theory.normTerm o = o) (hout : GFact.Out o ∈ s.linear ∨ o ∈ K.kd)
    (havail : ∀ P ∈ avail, P.isPersistent = true ∧ P ∈ s.persistent)
    (hnamed : D.freshNames = true → target.freshFree = false)
    (h : extractKD registry D.kdBeforeKu avail o path target K = some (steps, K')) :
    ∃ s', Run registry D B s K (traceOfD registry steps) s' K' ∧
      (s'.linear = s.linear ∨ s.linear = s'.linear + {GFact.Out o}) ∧ target ∈ K'.kd ∧
      K'.ku = K.ku := by
  unfold extractKD at h
  split at h
  · rename_i st0 chain hst0 hchain
    simp only at h
    split at h
    · rename_i hlast
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hlast
      have hc := chain?_spec _ _ _ hchain
      -- the target is a subterm of every position, so each has a fresh name if it has
      have hsub : ∀ y ∈ (st0, o) :: chain, z.2.IsSubterm y.2 := by
        intro y hy
        obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hy
        rcases getLast?_append_cons (by rw [heq] at hz; exact hz) with rfl | hzl
        · exact .refl _
        · exact (chain_after hc heq).subterm z hzl
      have hnm : D.freshNames = true → ∀ y ∈ (st0, o) :: chain, y.2.freshFree = false := by
        intro hD y hy
        cases hff : y.2.freshFree with
        | false => rfl
        | true =>
            have := GTerm.freshFree_of_subterm (hsub y hy) hff
            rw [hnamed hD] at this
            cases this
      have hzmem : z ∈ (st0, o) :: chain := by
        obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hz
        rw [hys]
        simp
      rcases resume_spec K ((st0, o) :: chain) with ⟨heq, hall⟩ | ⟨pre, x, heq, hx, hall⟩
      · -- nothing is known: `irecv`, then the whole chain
        rw [heq, emit] at h
        split at h
        · cases h
        · rename_i hcond
          split at h
          · rename_i steps₂ K₂ hemit
            cases h
            have ho : o ∉ K.kd := hall _ (List.mem_cons_self ..)
            obtain ⟨s₁, r₁, l₁⟩ := irecv_run (D := D) (B := B) (s := s) hno hst0
              (hout.resolve_right ho) ho
              (fun hD hin => hcond (by rw [hD, List.contains_iff_mem.mpr hin]; rfl))
              (fun hD => hnm hD _ (List.mem_cons_self ..))
            obtain ⟨s₂, r₂, l₂, m₂, k₂⟩ := emit_run chain o (K.addKD o) _ steps₂ s₁ hc
              ((r₁.agrees hag).2 _ (List.mem_cons_self ..)) (r₁.agrees hag)
              (fun P hP => ⟨(havail P hP).1, r₁.persistent_subset (havail P hP).2⟩)
              (fun y hy hin => by
                rcases List.mem_cons.mp hin with heq | hin
                · have := hc.sizeOf_lt y hy
                  rw [heq] at this
                  exact lt_irrefl _ this
                · exact hall y (List.mem_cons_of_mem _ hy) hin)
              (fun hD y hy => hnm hD y (List.mem_cons_of_mem _ hy)) hemit
            refine ⟨s₂, by
                rw [show st0 :: steps₂ = [st0] ++ steps₂ from rfl, traceOfD_append]
                exact r₁.append r₂,
              .inr (by rw [l₂]; exact l₁), ?_, k₂⟩
            rcases List.mem_cons.mp hzmem with rfl | hzc
            · exact r₂.kd_subset (List.mem_cons_self ..)
            · exact m₂ z hzc
          · cases h
      · -- resumed after the deepest known position
        generalize resume K ((st0, o) :: chain) = rest at h heq hall
        obtain ⟨s', r, l, m, k⟩ := emit_run rest x.2 K K' steps s (chain_after hc heq)
          (hag.2 _ hx) hag havail hall
          (fun hD y hy => hnm hD y (by
            rw [heq]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ hy))) h
        refine ⟨s', r, .inl l, ?_, k⟩
        rcases getLast?_append_cons (by rw [heq] at hz; exact hz) with rfl | hzr
        · exact r.kd_subset hx
        · exact m z hzr
    · cases h
  · cases h

end Extract

/-! ## What a derivation yields and consumes -/

/-- **What a derivation of a fact leaves in the state**: the fact, among the persistent facts.
For `KD t` with `t` without a fresh name, under the fresh-names criterion, it is `KU t`: no trace
the criteria keep has that `KD`, and whatever would lift it finds its `KU`. -/
def Yields (D : CriteriaData Sig) (s : GState Sig) : GFact Sig → Prop
  | .KU t => GFact.KU t ∈ s.persistent
  | .KD t =>
      if D.freshNames && t.freshFree then GFact.KU t ∈ s.persistent
      else GFact.KD t ∈ s.persistent
  | f => f ∈ s

/-- **What a derivation consumes**, from the state `s` to the state `s'`: nothing, or the output
its first ingredient fact names, once. -/
def Consumes (s s' : GState Sig) (ingredients : List (GFact Sig)) : Prop :=
  s'.linear = s.linear ∨
    ∃ o, ingredients.head? = some (.Out o) ∧ s.linear = s'.linear + {GFact.Out o}

end Derivation

/-! ## The shapes -/

namespace DerivationShape

open Derivation

/-- **The terms a derivation of a shape may build**: conclude `KU` of by a step that is no
`coerce`.  A construction builds the queried term.  Every other shape builds only terms without
a fresh name, from public names, and transparent applications, from their components. -/
def Builds (D : CriteriaData Sig) : DerivationShape → GFact Sig → Sig.GTerm → Prop
  | .construct, fact, t => fact = .KU t
  | _, _, t => t.freshFree = true ∨ transparentAt D.transparent t = true

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {known known' : Knowledge Sig}
  {s : GState Sig} {steps : List (StepD Sig)} {ingredients : List (GFact Sig)}

/-- **The construction runs**: `ku_f` from the arguments' `KU`, unless the fact is known. -/
theorem run_construct (hs : registry.theory.ConstructorStructural) {t : Sig.GTerm}
    (hag : known.Agrees s) (hsup : known.Supplies s ingredients)
    (hco : t.constructorOnly = true) (hwf : t.wellFormed = true)
    (h : DerivationShape.construct.run registry D known (.KU t) ingredients =
      some (steps, known')) :
    ∃ s', Run registry D (DerivationShape.construct.Builds D (.KU t)) s known
        (traceOfD registry steps) s' known' ∧
      GFact.KU t ∈ s'.persistent ∧ s'.linear = s.linear := by
  cases t with
  | fresh n => simp [DerivationShape.run] at h
  | const c => simp [DerivationShape.run] at h
  | func f args =>
      rw [DerivationShape.run] at h
      split at h
      · rename_i hk
        cases h
        exact ⟨s, .nil _ _, hag.1 _ (List.contains_iff_mem.mp hk), rfl⟩
      · rename_i hk
        split at h
        · rename_i hing
          obtain ⟨st, hst, heq⟩ := Option.map_eq_some_iff.mp h
          cases heq
          subst hing
          obtain ⟨s', hrun, hlin⟩ := kuApply_run (D := D)
            (B := DerivationShape.construct.Builds D (.KU (.func f args))) (s := s) hs hst hco hwf
            hsup.ku (fun hin => hk (List.contains_iff_mem.mpr hin)) rfl
          exact ⟨s', hrun, (hrun.agrees hag).1 _ (List.mem_cons_self ..), hlin⟩
        · cases h

/-- **The lift runs**: from `KD t`, the first ingredient fact, to `KU t`; a `coerce`, the
rebuilding of a transparent application from its components, or the construction of a term
without a fresh name from public names. -/
theorem run_lift (hs : registry.theory.ConstructorStructural) {t : Sig.GTerm}
    (hag : known.Agrees s) (hsup : known.Supplies s ingredients)
    (hco : t.constructorOnly = true) (hwf : t.wellFormed = true)
    (h : DerivationShape.lift.run registry D known (.KU t) ingredients = some (steps, known')) :
    ∃ s', Run registry D (DerivationShape.lift.Builds D (.KU t)) s known
        (traceOfD registry steps) s' known' ∧
      GFact.KU t ∈ s'.persistent ∧ s'.linear = s.linear := by
  cases ingredients with
  | nil => simp [DerivationShape.run] at h
  | cons g rest =>
      cases g with
      | KD t' =>
          rw [DerivationShape.run] at h
          split at h
          · rename_i heq
            subst heq
            obtain ⟨s', hrun, hlin, hm, -⟩ := liftKU_run
              (B := DerivationShape.lift.Builds D (.KU t')) hs (fun u hu => Or.inl hu)
              (fun u hu => Or.inr hu) t' hco hwf known known' steps s hag (.inr hsup.1) h
            exact ⟨s', hrun, (hrun.agrees hag).1 _ hm, hlin⟩
          · cases h
      | _ => simp [DerivationShape.run] at h

/-- The first ingredient fact of an instance is normalized, so its output is. -/
private theorem out_normalized {o : Sig.GTerm} {keys : List (GFact Sig)}
    (hnorm : ∀ g ∈ GFact.Out o :: keys, registry.theory.FactNormalized g) :
    registry.theory.normTerm o = o := by
  have := hnorm _ (List.mem_cons_self ..)
  simpa [GTheory.FactNormalized, registry.theory.normFact_eq, GFact.mapTerms] using this

/-- **The extraction runs**: from the output, the first ingredient fact, and the keys, to `KD` of
the position: `irecv` and the path's deconstruction steps, from the deepest position whose `KD`
is known.  Under the fresh-names criterion, for a position without a fresh name, it is the
construction of the position's `KU` from public names instead. -/
theorem run_extract (hs : registry.theory.ConstructorStructural) {path : List (Nat × Nat)}
    {t : Sig.GTerm} (hag : known.Agrees s) (hsup : known.Supplies s ingredients)
    (hnorm : ∀ g ∈ ingredients, registry.theory.FactNormalized g)
    (hco : t.constructorOnly = true) (hwf : t.wellFormed = true)
    (h : (DerivationShape.extract path).run registry D known (.KD t) ingredients =
      some (steps, known')) :
    ∃ s', Run registry D ((DerivationShape.extract path).Builds D (.KD t)) s known
        (traceOfD registry steps) s' known' ∧
      Yields D s' (.KD t) ∧ Consumes s s' ingredients := by
  cases ingredients with
  | nil => simp [DerivationShape.run] at h
  | cons g keys =>
      cases g with
      | Out o =>
          rw [DerivationShape.run] at h
          split at h
          · rename_i hc
            obtain ⟨s', hrun, hlin, hm, -⟩ := publicKU_run
              (B := (DerivationShape.extract path).Builds D (.KD t)) hs (fun u hu => Or.inl hu) t
              (Bool.and_eq_true .. ▸ hc).2 hco hwf known known' steps s hag h
            refine ⟨s', hrun, ?_, .inl hlin⟩
            rw [Yields, ite_eq_left hc]
            exact (hrun.agrees hag).1 _ hm
          · rename_i hc
            obtain ⟨s', hrun, hlin, hm, -⟩ := extractKD_run
              (B := (DerivationShape.extract path).Builds D (.KD t)) hag (out_normalized hnorm)
              hsup.1 hsup.2 (fun hD => by simpa [hD] using hc) h
            refine ⟨s', hrun, ?_, ?_⟩
            · rw [Yields, ite_eq_right hc]
              exact (hrun.agrees hag).2 _ hm
            · rcases hlin with h | h
              · exact .inl h
              · exact .inr ⟨o, rfl, h⟩
      | _ => simp [DerivationShape.run] at h

/-- **The extraction and the lift run**: from the output, the first ingredient fact, and the
keys, to `KU` of the position: the extraction to its `KD`, then the lift; nothing if the `KU` is
known, and the construction from public names if the position has no fresh name. -/
theorem run_extractLift (hs : registry.theory.ConstructorStructural) {path : List (Nat × Nat)}
    {t : Sig.GTerm} (hag : known.Agrees s) (hsup : known.Supplies s ingredients)
    (hnorm : ∀ g ∈ ingredients, registry.theory.FactNormalized g)
    (hco : t.constructorOnly = true) (hwf : t.wellFormed = true)
    (h : (DerivationShape.extractLift path).run registry D known (.KU t) ingredients =
      some (steps, known')) :
    ∃ s', Run registry D ((DerivationShape.extractLift path).Builds D (.KU t)) s known
        (traceOfD registry steps) s' known' ∧
      GFact.KU t ∈ s'.persistent ∧ Consumes s s' ingredients := by
  cases ingredients with
  | nil => simp [DerivationShape.run] at h
  | cons g keys =>
      cases g with
      | Out o =>
          rw [DerivationShape.run] at h
          split at h
          · rename_i hk
            cases h
            exact ⟨s, .nil _ _, hag.1 _ (List.contains_iff_mem.mp hk), .inl rfl⟩
          · split at h
            · rename_i hff
              obtain ⟨s', hrun, hlin, hm, -⟩ := publicKU_run
                (B := (DerivationShape.extractLift path).Builds D (.KU t)) hs
                (fun u hu => Or.inl hu) t hff hco hwf known known' steps s hag h
              exact ⟨s', hrun, (hrun.agrees hag).1 _ hm, .inl hlin⟩
            · rename_i hff
              unfold Piece.andThen at h
              split at h
              · rename_i steps₁ K₁ h₁
                split at h
                · rename_i steps₂ K₂ h₂
                  cases h
                  obtain ⟨s₁, r₁, l₁, m₁, -⟩ := extractKD_run
                    (B := (DerivationShape.extractLift path).Builds D (.KU t)) hag
                    (out_normalized hnorm) hsup.1 hsup.2 (fun _ => by simpa using hff) h₁
                  obtain ⟨s₂, r₂, l₂, m₂, -⟩ := liftKU_run
                    (B := (DerivationShape.extractLift path).Builds D (.KU t)) hs
                    (fun u hu => Or.inl hu) (fun u hu => Or.inr hu) t hco hwf K₁ _ steps₂ s₁
                    (r₁.agrees hag)
                    (.inr (.inl ((r₁.agrees hag).2 _ m₁))) h₂
                  refine ⟨s₂, by rw [traceOfD_append]; exact r₁.append r₂,
                    ((r₁.append r₂).agrees hag).1 _ m₂, ?_⟩
                  rcases l₁ with h | h
                  · exact .inl (l₂.trans h)
                  · exact .inr ⟨o, rfl, by rw [l₂]; exact h⟩
                · cases h
              · cases h
      | _ => simp [DerivationShape.run] at h

/-- **A recorded derivation runs.**  Over a structural normalizer, at a well-formed instance
built from constructors, for a shape that is no extraction modulo the equations: from a state
that supplies the ingredient facts and that the knowledge agrees with, the steps `run` returns
are a derivation run (`Derivation.Run`) to a state that yields the queried fact, with the
knowledge `run` returns, and they consume nothing but the output of the first ingredient
fact. -/
theorem run_sound (hs : registry.theory.ConstructorStructural) (d : DerivationShape)
    (hd : d.modulo = false)
    {fact : GFact Sig} (hag : known.Agrees s) (hsup : known.Supplies s ingredients)
    (hnorm : ∀ g ∈ ingredients, registry.theory.FactNormalized g)
    (hdf : fact.DestructorFree) (hwf : fact.TermsWellFormed)
    (h : d.run registry D known fact ingredients = some (steps, known')) :
    ∃ s', Run registry D (d.Builds D fact) s known (traceOfD registry steps) s' known' ∧
      Yields D s' fact ∧ Consumes s s' ingredients := by
  cases d with
  | construct =>
      cases fact with
      | KU t =>
          obtain ⟨s', hrun, hy, hl⟩ := run_construct hs hag hsup (hdf t (by simp [GFact.terms]))
            (hwf t (by simp [GFact.terms])) h
          exact ⟨s', hrun, hy, .inl hl⟩
      | _ => simp [DerivationShape.run] at h
  | lift =>
      cases fact with
      | KU t =>
          obtain ⟨s', hrun, hy, hl⟩ := run_lift hs hag hsup (hdf t (by simp [GFact.terms]))
            (hwf t (by simp [GFact.terms])) h
          exact ⟨s', hrun, hy, .inl hl⟩
      | _ => simp [DerivationShape.run] at h
  | extract path =>
      cases fact with
      | KD t =>
          exact run_extract hs hag hsup hnorm (hdf t (by simp [GFact.terms]))
            (hwf t (by simp [GFact.terms])) h
      | _ => simp [DerivationShape.run] at h
  | extractLift path =>
      cases fact with
      | KU t =>
          exact run_extractLift hs hag hsup hnorm (hdf t (by simp [GFact.terms]))
            (hwf t (by simp [GFact.terms])) h
      | _ => simp [DerivationShape.run] at h
  | extractModulo path => simp [DerivationShape.modulo] at hd
  | extractLiftModulo path => simp [DerivationShape.modulo] at hd

/-- The steps of a derivation are the steps of its run. -/
theorem steps_eq_some {d : DerivationShape} {fact : GFact Sig} :
    d.steps registry D known fact ingredients = some steps ↔
      ∃ known', d.run registry D known fact ingredients = some (steps, known') := by
  simp [DerivationShape.steps]

end DerivationShape

/-! ## The certificate of a case -/

/-- **The certificate of the derivation a case records**, for the queried fact `F` and under the
criteria data `D`: at every well-formed instance built from constructors, from every state that
supplies the case's ingredient facts and that the knowledge agrees with, the steps `run` returns
are a derivation run (`Derivation.Run`) to a state that yields the queried fact
(`Derivation.Yields`), with the knowledge `run` returns, and they consume nothing but the output
of the first ingredient fact (`Derivation.Consumes`).

What the run gives is read off it: its steps fire one after the other and the returned knowledge
agrees with the state reached (`runs`), each step meets the criteria on single steps
(`stepLocal`), and each derives one attacker fact and logs only `KU` (`quiet`). -/
structure FactSourceCase.DerivationSound (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (F : GFactPattern Sig) (c : FactSourceCase Sig) (d : DerivationShape) : Prop where
  run : ∀ (tv : Sig.TermValuation) (s : GState Sig) (known known' : Knowledge Sig)
    (steps : List (StepD Sig)), known.Agrees s →
    known.Supplies s (c.ingredientFacts.map (·.evalT registry.theory tv)) →
    (F.evalT registry.theory tv).DestructorFree → (F.evalT registry.theory tv).TermsWellFormed →
    d.run registry D known (F.evalT registry.theory tv)
        (c.ingredientFacts.map (·.evalT registry.theory tv)) = some (steps, known') →
    ∃ s', Derivation.Run registry D (d.Builds D (F.evalT registry.theory tv)) s known
        (traceOfD registry steps) s' known' ∧
      Derivation.Yields D s' (F.evalT registry.theory tv) ∧
      Derivation.Consumes s s' (c.ingredientFacts.map (·.evalT registry.theory tv))

namespace FactSourceCase.DerivationSound

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {F : GFactPattern Sig}
  {c : FactSourceCase Sig} {d : DerivationShape} (h : c.DerivationSound registry D F d)
  {tv : Sig.TermValuation} {s : GState Sig} {known known' : Knowledge Sig}
  {steps : List (StepD Sig)} (hag : known.Agrees s)
  (hsup : known.Supplies s (c.ingredientFacts.map (·.evalT registry.theory tv)))
  (hdf : (F.evalT registry.theory tv).DestructorFree)
  (hwf : (F.evalT registry.theory tv).TermsWellFormed)
  (hrun : d.run registry D known (F.evalT registry.theory tv)
    (c.ingredientFacts.map (·.evalT registry.theory tv)) = some (steps, known'))

include h hag hsup hdf hwf hrun

/-- **It runs**: the steps fire one after the other, and end in a state that yields the queried
fact, that the returned knowledge agrees with, and that lacks nothing but the output of the
first ingredient fact. -/
theorem runs : ∃ s', GSteps registry s (traceOfD registry steps) s' ∧
    Derivation.Yields D s' (F.evalT registry.theory tv) ∧ known'.Agrees s' ∧
    Derivation.Consumes s s' (c.ingredientFacts.map (·.evalT registry.theory tv)) := by
  obtain ⟨s', r, y, cons⟩ := h.run tv s known known' steps hag hsup hdf hwf hrun
  exact ⟨s', r.steps, y, r.agrees hag, cons⟩

/-- **Its steps meet the criteria on single steps**: a `coerce` concludes `KU` of no transparent
application (pairing), and, under the fresh-names criterion, no step concludes `KD` of a term
without a fresh name. -/
theorem stepLocal : ∀ st ∈ traceOfD registry steps,
    (st.lawfulRule = AttackerRules.coerce Sig → ∀ u, GFact.KU u ∈ st.conclusion →
      Derivation.transparentAt D.transparent u = false) ∧
    (D.freshNames = true → KDHasFreshName st) := by
  obtain ⟨s', r, -, -⟩ := h.run tv s known known' steps hag hsup hdf hwf hrun
  exact fun st hst => ⟨r.coerce_not_transparent st hst, fun hD => r.freshNames hD st hst⟩

/-- **Its steps are quiet**: each logs only `KU` actions, derives one attacker fact, its only
conclusion, and consumes nothing, unless it is the receipt of an output, whose one premise is
that output. -/
theorem quiet : ∀ st ∈ traceOfD registry steps,
    (∀ a ∈ st.label, a.isKU = true) ∧ (∃ t, st.Derives (.KU t) ∨ st.Derives (.KD t)) ∧
    (filterLinear st.premise = 0 ∨ ∃ t, st.premise = {GFact.Out t} ∧ st.Derives (.KD t)) := by
  obtain ⟨s', r, -, -⟩ := h.run tv s known known' steps hag hsup hdf hwf hrun
  exact fun st hst => ⟨r.label_isKU st hst, r.derives st hst, r.premise_linear st hst⟩

end FactSourceCase.DerivationSound

/-- **Every case that records a derivation has its certificate**, over a structural normalizer,
whatever the queried fact and the criteria data, unless the derivation is an extraction modulo
the equations: `run` checks the steps it emits at the instance
(`DerivationShape.run_sound`). -/
theorem FactSourceCase.derivationSound {registry : GRuleRegistry Sig}
    (hs : registry.theory.ConstructorStructural) (D : CriteriaData Sig) (F : GFactPattern Sig)
    (c : FactSourceCase Sig) (d : DerivationShape) (hd : d.modulo = false) :
    c.DerivationSound registry D F d :=
  ⟨fun _ _ _ _ _ hag hsup hdf hwf h => d.run_sound hs hd hag hsup (fun g hg => by
    obtain ⟨G, -, rfl⟩ := List.mem_map.mp hg
    exact registry.theory.normFact_normalized _) hdf hwf h⟩

/-! ## Exact sources -/

/-- **The derivation certificate of a refined source query**: every case it returns, from any
supply, records a derivation, with its certificate (`FactSourceCase.DerivationSound`) under every
criteria data.  A case without a recorded derivation makes the query not exact. -/
def RefinedSources.Exact {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (R : RefinedSources registry F) : Prop :=
  ∀ (next : Supply) (ctx : Ctx Sig) (cases : List (FactSourceCase Sig)),
    R.alternatives next ctx = some cases →
    ∀ c ∈ cases, ∃ d, c.derivation = some d ∧
      ∀ D : CriteriaData Sig, c.DerivationSound registry D F d

/-- **A source set is exact** when its refinement, if any, is.  The rules of a source set need
no derivation: a step of one of them is its own. -/
def Sources.Exact {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) : Prop :=
  ∀ R ∈ S.refined, R.Exact

/-- **A source-refinement schema is exact** when the source set it gives for every matcher
substitution is: every case of every instantiation records a derivation with its certificate. -/
def SourceRefinement.Exact {registry : GRuleRegistry Sig} (r : SourceRefinement registry) :
    Prop :=
  ∀ σ, (r.sourcesFor σ).Exact

/-- The raw sources are exact: they have no refinement. -/
theorem GRuleRegistry.rawSources_exact (registry : GRuleRegistry Sig) (F : GFactPattern Sig) :
    (registry.rawSources F).Exact :=
  fun _ h => nomatch h

/-- A refined source query whose every case records a derivation that is no extraction modulo
the equations is exact, over a structural normalizer. -/
theorem RefinedSources.exact_of_recorded {registry : GRuleRegistry Sig}
    (hs : registry.theory.ConstructorStructural) {F : GFactPattern Sig}
    {R : RefinedSources registry F}
    (h : ∀ next ctx cases, R.alternatives next ctx = some cases → ∀ c ∈ cases,
      ∃ d, c.derivation = some d ∧ d.modulo = false) :
    R.Exact := by
  intro next ctx cases hcases c hc
  obtain ⟨d, hd, hm⟩ := h next ctx cases hcases c hc
  exact ⟨d, hd, fun D => FactSourceCase.derivationSound hs D F c d hm⟩

/-- **The raw sources, refined under a condition, are exact** when the refinement is. -/
theorem GRuleRegistry.rawSources_dite_exact (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) {c : Prop} [Decidable c] {R : c → RefinedSources registry F}
    (hR : ∀ h, (R h).Exact) :
    (if h : c then ({ registry.rawSources F with refined := some (R h) } : Sources registry F)
      else registry.rawSources F).Exact := by
  by_cases h : c
  · rw [dite_eq_left h]
    exact fun _ hm => Option.some.inj hm ▸ hR h
  · rw [dite_eq_right h]
    exact registry.rawSources_exact F

/-- **A derivation certificate for a list of refinements**, found by instance search: every
refinement of `refs` is exact.  It is to explaining an attacker fact of a solved leaf what
`CertifiedSources` is to covering it: a fact a case of an exact refinement solved comes about by
the case's recorded derivation, which runs and meets the criteria on single steps.  The
instances below cover the empty list and appends, and the frontend registers one for the sources
it derives (`RegistrySources.derivedDefaultSourcesStructural_exact`).  A list with a case that
records no derivation has none. -/
class ExactSources {registry : GRuleRegistry Sig} (refs : List (SourceRefinement registry)) :
    Prop where
  exact : ∀ r ∈ refs, r.Exact

instance ExactSources.nil {registry : GRuleRegistry Sig} :
    ExactSources ([] : List (SourceRefinement registry)) :=
  ⟨fun _ h => nomatch h⟩

instance ExactSources.append {registry : GRuleRegistry Sig}
    {refs refs' : List (SourceRefinement registry)} [h : ExactSources refs]
    [h' : ExactSources refs'] : ExactSources (refs ++ refs') :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.exact r) (h'.exact r)⟩

/-- **The source set an exact list resolves a query to is exact**: the first schema that matches
gives it, and the raw sources are exact. -/
theorem GRuleRegistry.resolveSources_exact (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.Exact) →
      ∀ F, (registry.resolveSources refs F).Exact
  | [], _, F => registry.rawSources_exact F
  | r :: rest, hrefs, F => by
      have cast : ∀ {G : GFactPattern Sig} (heq : G = F) (S' : Sources registry G), S'.Exact →
          (heq ▸ S' : Sources registry F).Exact := by
        intro G heq S' hS'
        subst heq
        exact hS'
      simp only [GRuleRegistry.resolveSources]
      split
      · rename_i sources h
        unfold SourceRefinement.resolve? at h
        split at h
        · exact nomatch h
        · exact Option.some.inj h ▸ cast _ _ (hrefs r (List.mem_cons_self ..) _)
      · exact registry.resolveSources_exact
          (fun r' hr' => hrefs r' (List.mem_cons_of_mem _ hr')) F

/-! ## Sources that record their attacker steps -/

/-- **A case records the attacker steps of its derivation** of the queried fact `F`, in the
context it adds (`FactSourceCase.added`):

* an extraction (`extract`, `extractLift`), from its first ingredient `Out o`, records the `KD`
  of every term its path passes through as a conclusion of a step before the query
  (`pathSteps o path ⊆ concluded`): the receipt and each deconstruction step.  The lift's steps,
  a pair's projections, are not recorded: which it takes depends on the instance;
* a construction of `KU(f(args))` records its step (`built`): the rule `ku_f`, which logs the
  query's `KU`;
* a lift records nothing: its steps depend on the instance;
* an extraction modulo the equations records nothing it could: the terms its path passes through
  are no arguments of one another;
* a case without a derivation has no steps to record.

A case records no building step but a construction's (`built` is `none` otherwise): the steps a
leaf records loosely, without a node, are then the attacker's constructions
(`Search.LooseSteps`).  So the merges and the ordering of deconstruction before construction,
which read recorded conclusions, logged `KU` and the rules at the slots, see the steps of the
derivation as the steps of the leaf. -/
def FactSourceCase.RecordsSteps (F : GFactPattern Sig) (c : FactSourceCase Sig) : Prop :=
  match c.derivation, c.ingredientFacts, F with
  | some (.extract path), .Out o :: _, _ =>
      (∀ G ∈ pathSteps o path, G ∈ c.concluded) ∧ c.built = none
  | some (.extractLift path), .Out o :: _, _ =>
      (∀ G ∈ pathSteps o path, G ∈ c.concluded) ∧ c.built = none
  | some .construct, _, .KU (.func f args) =>
      c.built = some (AttackerRules.kuApplyLawful Sig f, .func f args)
  | some .lift, _, _ => c.built = none
  | none, _, _ => c.built = none
  | _, _, _ => False

/-- **The building step a case that records its steps records is a construction**: the rule
`ku_f` of a symbol `f`. -/
theorem FactSourceCase.RecordsSteps.built_construction {F : GFactPattern Sig}
    {c : FactSourceCase Sig} (h : c.RecordsSteps F) :
    ∀ b ∈ c.built, ∃ f, b.1 = AttackerRules.kuApplyLawful Sig f := by
  intro b hb
  unfold FactSourceCase.RecordsSteps at h
  split at h <;> first
    | (rw [h.2] at hb; cases hb)
    | (rw [h] at hb; cases hb; exact ⟨_, rfl⟩)
    | (rw [h] at hb; cases hb)
    | exact h.elim

/-- **A refined source query records its steps**: every case it returns, from any supply, records
the attacker steps of its derivation (`FactSourceCase.RecordsSteps`). -/
def RefinedSources.RecordsSteps {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (R : RefinedSources registry F) : Prop :=
  ∀ (next : Supply) (ctx : Ctx Sig) (cases : List (FactSourceCase Sig)),
    R.alternatives next ctx = some cases → ∀ c ∈ cases, c.RecordsSteps F

/-- **A source set records its steps** when its refinement, if any, does: a step of one of its
rules is a step of the leaf. -/
def Sources.RecordsSteps {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) : Prop :=
  ∀ R ∈ S.refined, R.RecordsSteps

/-- **A source-refinement schema records its steps** when the source set it gives for every
matcher substitution does. -/
def SourceRefinement.RecordsSteps {registry : GRuleRegistry Sig} (r : SourceRefinement registry) :
    Prop :=
  ∀ σ, (r.sourcesFor σ).RecordsSteps

/-- The raw sources record their steps: they have no refinement. -/
theorem GRuleRegistry.rawSources_recordsSteps (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) : (registry.rawSources F).RecordsSteps :=
  fun _ h => nomatch h

/-- **The raw sources, refined under a condition, record their steps** when the refinement
does. -/
theorem GRuleRegistry.rawSources_dite_recordsSteps (registry : GRuleRegistry Sig)
    (F : GFactPattern Sig) {c : Prop} [Decidable c] {R : c → RefinedSources registry F}
    (hR : ∀ h, (R h).RecordsSteps) :
    (if h : c then ({ registry.rawSources F with refined := some (R h) } : Sources registry F)
      else registry.rawSources F).RecordsSteps := by
  by_cases h : c
  · rw [dite_eq_left h]
    exact fun _ hm => Option.some.inj hm ▸ hR h
  · rw [dite_eq_right h]
    exact registry.rawSources_recordsSteps F

/-- **The source set a list that records its steps resolves a query to records its steps**: the
first schema that matches gives it, and the raw sources record theirs. -/
theorem GRuleRegistry.resolveSources_recordsSteps (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.RecordsSteps) →
      ∀ F, (registry.resolveSources refs F).RecordsSteps
  | [], _, F => registry.rawSources_recordsSteps F
  | r :: rest, hrefs, F => by
      have cast : ∀ {G : GFactPattern Sig} (heq : G = F) (S' : Sources registry G),
          S'.RecordsSteps → (heq ▸ S' : Sources registry F).RecordsSteps := by
        intro G heq S' hS'
        subst heq
        exact hS'
      simp only [GRuleRegistry.resolveSources]
      split
      · rename_i sources h
        unfold SourceRefinement.resolve? at h
        split at h
        · exact nomatch h
        · exact Option.some.inj h ▸ cast _ _ (hrefs r (List.mem_cons_self ..) _)
      · exact registry.resolveSources_recordsSteps
          (fun r' hr' => hrefs r' (List.mem_cons_of_mem _ hr')) F

/-- **Sources that record their attacker steps**, found by instance search: every refinement of
`refs` records the steps of the derivation each of its cases stands for
(`SourceRefinement.RecordsSteps`).  It is a requirement on a model's sources that the statement
that a solved leaf yields an attack takes (`SearchReachable.attack_of_solved`): the solved
check's conditions on the merges and on the ordering of deconstruction before construction read
the leaf, and a derivation whose steps the leaf does not record could conclude a `KD` that the
leaf's construction of the same message comes after.  The instances below cover the empty list
and appends, and the frontend registers one for the sources it derives
(`RegistrySources.derivedDefaultSourcesStructural_recordsSteps`), next to `ExactSources`: a
model proves nothing for it. -/
class StepRecordingSources {registry : GRuleRegistry Sig}
    (refs : List (SourceRefinement registry)) : Prop where
  recorded : ∀ r ∈ refs, r.RecordsSteps

instance StepRecordingSources.nil {registry : GRuleRegistry Sig} :
    StepRecordingSources ([] : List (SourceRefinement registry)) :=
  ⟨fun _ h => nomatch h⟩

instance StepRecordingSources.append {registry : GRuleRegistry Sig}
    {refs refs' : List (SourceRefinement registry)} [h : StepRecordingSources refs]
    [h' : StepRecordingSources refs'] : StepRecordingSources (refs ++ refs') :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.recorded r) (h'.recorded r)⟩

/-! ## The built-in criteria -/

/-- **A derivation run under the built-in criteria meets their criteria on single steps**: with
the data read off the criteria and their evidence (`Builtin.evidence`), which the search and
`certify` run with, no step of the run coerces an application of a transparent head, and, when
the criteria include fresh names, no step concludes `KD` of a term without a fresh name. -/
theorem Derivation.Run.stepLocal_builtin {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {hm : MergeFacts registry}
    {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    {normal : Option (NormalConstruction.Requirements registry)}
    {B : Sig.GTerm → Prop}
    {s s' : GState Sig} {K K' : Knowledge Sig} {dt : GDetailedTrace Sig}
    (h : Derivation.Run registry
      (@RedundancyCriteria.checkerData Sig registry
        (Builtin.criteria registry heads fresh order normal)
        (Builtin.evidence registry heads hm fresh order normal)) B s K dt s' K') :
    pairingCriterion registry heads dt ∧ (fresh.isSome = true → freshNamesCriterion dt) :=
  ⟨h.pairing rfl, fun hf => h.freshNames hf⟩

end Tamalean.Core
