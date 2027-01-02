module

public import Tamalean.Metatheory.Theories.NormalForm.Mode

/-!
# What the first pass keeps, as a mode

The blocks of `OrderGap` (`OrderCore`) grow a run that keeps what the first pass of deconstruction
before construction keeps (`DeductionOrder.Kept`), and may have steps some step may not follow
(`DeductionOrder.GrowsBy … true`).  `Mode.kept` gives the closures' steps there:

* `KU` of a known term by the derivation that projects only what the run does not know
  (`DeductionOrder.kuFromKD`), never by a `coerce` of a transparent application;
* a normal construction, which concludes no `KD`;
* a deconstruction at the first position only of a term the run has not as `KU`, so that no `KD`
  of a term comes after its `KU`, and, with fresh names, only of a term with a fresh name;
* a term without a fresh name, with fresh names (`Free`), built from public names
  (`DeductionOrder.Grows.ofConstruction`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kdConcludedIn kd_mem_iff kuConcludedIn ku_mem_iff)
open Tamalean.Metatheory.DeductionOrder (Kept Grows GrowsBy FreshFacts Unfollowed kuFromKD_spec)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D D₀ : TheoryDeduction Sig}

/-- **What the first pass keeps, as a mode**: runs that keep it (`Kept`), blocks that grow them
and may have steps some step may not follow (`GrowsBy … true`), and, with fresh names, terms
without one built from public names.  It reads normal construction's check at `D₀`'s symbols, the
registry's shape, and of the run's tests `D` that their pairs that do not follow are of symbols
with an argument (`hs`) and that their symbols are not argument-wise (`harg`). -/
def Mode.kept (hok : NormalConstruction.okB registry D₀.inT = true)
    (hsplit : ∃ axioms ps thys, KnowledgeInvariant.ProtocolSplit registry axioms ps thys)
    (hA : D.AgreesOn D₀) (hL : D.LandsOff registry.theory D₀) (hs : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false)
    (heads : List (TransparentHead registry)) (fresh : Bool)
    (hF : fresh = true → FreshFacts registry D) : Mode registry D D₀ where
  agrees := hA
  landsOff := hL
  Inv := Kept registry D heads fresh
  Ext := GrowsBy registry D heads true fresh
  Free u := fresh = true ∧ u.freshFree = true
  CanKD t u := GFact.KU u ∉ t.persistent ∧ ¬ (fresh = true ∧ u.freshFree = true)
  deduction h := h.deduction
  refl h t := (Grows.refl h t).toBy true
  trans h₁ h₂ := h₁.trans h₂
  run h := h.run
  le h := h.le
  inv h := h.kept
  filter {acc blk t t'} hacc honce he := by
    obtain ⟨kept, u, hmu, hle, honce', hsub⟩ := appendNew_filter hacc honce he.run
    exact ⟨kept, u, ⟨hmu, he.le.trans hle, he.kept.sublist (List.Sublist.append_left hsub acc),
      fun st hst => he.silent st (hsub.subset hst), nofun⟩, hle, honce'⟩
  toKU {acc t v} hacc hk hv := by
    by_cases hku : GFact.KU v ∈ t.persistent
    · exact ⟨[], t, (Grows.refl hk t).toBy true, hku, fun _ h => absurd h List.not_mem_nil⟩
    · obtain ⟨t', gr, hKU⟩ := kuFromKD_spec hs harg
        (NormalConstruction.okB_parts hok).1 hF v acc t hacc hk (Known.normal hacc hv)
        (hv.resolve_left hku)
      exact ⟨_, t', gr.toBy true, hKU, gr.noUnfollowed⟩
  construct {acc t g args} hacc hk hg hlen hargs hN := by
    have hgd := NormalConstruction.okB_not_destructor hok hg
    obtain ⟨_, _, _, hsp⟩ := hsplit
    obtain ⟨t', he, hres⟩ := Extends.construction (D := D) (kuApply_mem_of_split hsp hgd)
      hk.deduction hlen (t := t) (fun a ha => by rw [(hargs a ha).1]; exact (hargs a ha).2)
      (fun _ => by
        rw [show args.map registry.theory.normTerm = args from
          (List.map_congr_left fun a ha => (hargs a ha).1).trans (List.map_id args),
          hA.normalApp g hg]
        exact hN)
    refine ⟨_, t', (Grows.of_extends hk he fun st hst => ?_).toBy true, hres⟩
    rw [List.mem_singleton.mp hst]
    exact DeductionOrder.construction_plain (g := g) rfl
  dstep {acc t g args} hacc hk hg hlen hi hargs hkeys hkd hadm hnf hcan := by
    obtain ⟨hku, hfree⟩ := hcan
    have hgd := NormalConstruction.okB_not_destructor hok hg
    obtain ⟨t', he, hres⟩ := Extends.deconstruction (D := D)
      (NormalConstruction.okB_kdTheory_mem hok hg hgd hi) hk.deduction hlen hi (t := t)
      (premises_of_keys hargs hkeys hkd) (by rw [hA.admits g hg]; exact hadm)
      (fun _ p hp hpg => hnf p ((hA.notFollows p (.inr (hpg ▸ hg))).mp hp) hpg)
    have hc := fun f => deconstructionStep_conclusion (registry := registry) (hgd := hgd) hlen
      (f := f)
    refine ⟨_, t', GrowsBy.of_extends_single hk he (fun hco => ?_) (fun f _ hr => ?_)
      (fun u hu => ?_) (fun hf u hu => ?_), rfl, hres, hc⟩
    · have := congrArg (·.rule) hco
      exact (coerce_ne_kdTheoryRule this.symm).elim
    · exact absurd (kdTheoryRule_inj hi hr).2 (by decide)
    · obtain rfl := GFact.KD.inj ((hc _).mp hu)
      cases h : kuConcludedIn acc (registry.theory.normTerm (.func g args))
      · rfl
      · exact absurd ((ku_mem_iff hacc).mpr h) hku
    · obtain rfl := GFact.KD.inj ((hc _).mp hu)
      cases h : (registry.theory.normTerm (.func g args)).freshFree
      · rfl
      · exact absurd ⟨hf, h⟩ hfree
  free {acc t g args} hacc hk hg hlen hargs hfree := by
    have hFf := hF hfree.1
    have hidem := registry.theory.normTerm_idempotent
    have hc : (GTerm.func g args).Constructible := by
      refine GTerm.constructible_func (NormalConstruction.okB_not_destructor hok hg) hlen
        fun a ha => ?_
      rcases hargs a ha with h | h
      · exact hFf.reachable hacc _ (GState.mem_def.mpr (.inr h)) _ (by simp [GFact.terms])
      · exact hFf.reachable hacc _ (GState.mem_def.mpr (.inr h)) _ (by simp [GFact.terms])
    obtain ⟨t', gr, hKU⟩ := Grows.ofConstruction hFf hk (hidem _) hfree.2
      (hFf.laws.constructible _ hc.1 hc.2)
    exact ⟨_, t', gr.toBy true, hKU⟩

  canKD hacc _ hk hfree := ⟨fun h => hk (.inl h), hfree⟩

/-- What the first pass keeps builds from public names, with fresh names or without, where the
registry has what that needs (`DeductionOrder.Grows.ofConstruction`). -/
theorem Mode.kept_buildsPublic {hok : NormalConstruction.okB registry D₀.inT = true}
    {hsplit : ∃ axioms ps thys, KnowledgeInvariant.ProtocolSplit registry axioms ps thys}
    {hA : D.AgreesOn D₀}
    {hL : D.LandsOff registry.theory D₀} {hs : NotFollowsOk D}
    {harg : ∀ g, D.inT g = true → registry.theory.argwise g = false}
    {heads : List (TransparentHead registry)} {fresh : Bool}
    {hF : fresh = true → FreshFacts registry D} (hF' : FreshFacts registry D) :
    (Mode.kept hok hsplit hA hL hs harg heads fresh hF).BuildsPublic := fun _ hk hu hff hc => by
  obtain ⟨t', gr, hKU⟩ := Grows.ofConstruction hF' hk hu hff hc
  exact ⟨_, t', gr.toBy true, hKU⟩

namespace Requirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {nf : List (Sig.FunSym × Sig.FunSym)} (C : Requirements registry nf)

/-- **What the first pass keeps, as a mode**, for the requirements. -/
def kept (heads : List (TransparentHead registry)) (fresh : Bool)
    (hF : fresh = true → DeductionOrder.FreshFacts registry C.tests) :
    Mode registry C.tests C.tests :=
  Mode.kept C.normal.ok C.normal.split (.refl _) C.landsOff C.notFollowsOk
    (fun _ hg => C.normal.not_argwise hg) heads fresh hF

end Requirements

end Tamalean.Metatheory.Theories.NormalForm
