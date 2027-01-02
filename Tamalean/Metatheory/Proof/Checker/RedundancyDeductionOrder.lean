module

public import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionCriteria
public import Tamalean.Metatheory.Proof.Constraints.ImpossibleChainSound
public import Tamalean.Metatheory.Proof.Checker.ProductSplit

/-!
# Deconstruction before construction with normal deduction: the elimination

Deconstruction before construction (`DeconstructionFirst`, Tamarin's N6) is proved in
`DeconstructionFirst.lean` for a carrier without cancellation (a structural normalizer, or one
with ground equations), by an elimination that only removes and
rebases steps.  Under an equational theory with normal deduction (`normalDeduction`) that is not
enough: a step `d_exp_0(q^w, x)` whose premise `KD(q^w)` the elimination drops, since the
attacker built `q^w` first, concludes `KD(q^((w*x)↓))`, and normal deduction admits no other
step that concludes it (`q` is no exponentiation).  Its counterpart has `KU(q^((w*x)↓))`
instead, by `ku_exp(q, (w*x)↓)` after a construction of the merged exponent.  As in the papers
(CSF'12, extended version, Lemma 1), the counterpart is built step by step alongside the trace,
with the relation

    every fact that is no `KD` stays, and every `KD` stays as `KD` or as `KU`

(`AnswersKU`).  This file has the elimination for every theory whose normal deduction a registry
has, generic in what the theory supplies (`OrderClosure`):

* **the run built so far keeps** (`Kept`) normal deduction, pairing, the commutative criterion
  and the half of the criterion that the second pass does not establish: no step concludes
  `KD t` after a step concluding `KU t` (`NoKDAfterKU`); and derives nothing twice
  (`DerivedOnce`, by `appendNew`);
* **the derivation of `KU t` from `KD t` without coercing a transparent application**
  (`kuFromKD`), which, unlike pairing's (`deriveKU`), projects only the components the run does
  not know yet: a projection concludes `KD` of a component, which must come before its `KU`;
* **the answer of a step** (`answerWith`), appended without what would be derived twice:
  - nothing for a step that logs only `KU` and whose `KU` conclusions the run has as `KU`, its
    `KD` conclusions as `KU` or `KD` (`skippableKU`): this drops `KD t` after `KU t`, and the
    `coerce` that reads it;
  - the theory's block (`OrderClosure`) for a deconstruction at a theory symbol whose `KD`
    premise the run has only as `KU`, or where a step of the run that it may not follow concluded
    it (`kdByUnfollowed`), at a symbol where the theory's blocks have such steps (`unfollowed`,
    xor's `⊕`): a block under xor cancels part of a sum by `d_xor_0`, and a later `d_xor_0` of the
    trace that read what it concluded would follow it;
  - the walk down the carrier (normal deduction's `rebaseOnto`) for a destruction whose carrier
    the run has only as `KU`;
  - the step itself otherwise;
* **the second pass** is `DeconstructionFirst.coerceKnown`: a construction of a term the run
  deconstructed before becomes a `coerce`.

The theorems (`eliminate_traces`, `eliminate_criterion`, `kuFreeLabels_eliminate`,
`eliminate_kept`) hold on the traces that meet normal deduction, pairing and the commutative
criterion; the elimination's result meets them too, and the merges.

**Fresh names in the same pass.**  With the flag `fresh`, the first pass also establishes
Tamarin's forbidden-`KD` condition (`freshNamesCriterion`, `RedundancyFresh.lean`): no step
concludes `KD t` for a `t` without a fresh name.  The elimination of fresh names alone
(`freshEliminate`) removes every step that reads such a `KD`, which needs each of them to conclude
a subterm of what it reads; a theory with normal deduction has steps that do not (`d_exp`), so
here the run keeps the `KU` instead, and the relation already allows that:

* the run keeps the criterion too (`Kept.freshNames`), so every `KD` it has is of a term with a
  fresh name;
* the answer of a step that concludes `KD t` of a `t` without a fresh name, which the run does not
  know, is the construction of `KU t` from public names (`constructKU`); a later step that reads
  `KD t` is answered as any step whose `KD` premise the run has only as `KU`, which is what
  normal deduction's requirement on the rules that read `KD` (`readerOkB`) covers;
* the derivation of `KU` from `KD` builds a component without a fresh name, instead of projecting
  it (`kuFromKD`), and so does the theory's block (`OrderClosure`, which takes the flag).

The constructions are normal applications (`Grows.ofConstruction`): a term without a fresh name
in a reachable state is a normal form the construction rules build, and every application of a
theory symbol in a normal form is a normal application, which the theory proves (`FreshFacts`,
from `FreshRequirements`).  Deconstruction before construction with fresh names is then one
criterion, with one elimination (`freshStep`, `Builtin.criteria`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff kuConcludedIn_iff kdConcludedIn_iff destruction?_spec readsKD readsKD_of_mem concludesKU walkFuel KUShape kuArg?_eq_some kdArg?_eq_some)
open Tamalean.Engine.DeconstructionFirst (destruction? concludesKD kuArg? kdArg?)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace DeductionOrder

/-! ## What the run built so far keeps -/

/-- **No step concludes `KD t` after a step concluding `KU t`**: the half of deconstruction
before construction that the first pass establishes. -/
@[expose] def NoKDAfterKU (dt : GDetailedTrace Sig) : Prop :=
  PairwiseOrdered (fun a b : GStep Sig => ∀ t, GFact.KU t ∈ a.conclusion → GFact.KD t ∉ b.conclusion)
    dt

/-- The step is a deconstruction at the first argument of a symbol that some symbol does not
follow. -/
@[expose] def Unfollowed (D : TheoryDeduction Sig) (st : GStep Sig) : Prop :=
  ∃ p ∈ D.notFollows, st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0

/-- **What building `KU t` from public names needs of a registry with normal deduction `D`**:
`pub` and the construction rule of every constructor; every term of a reachable state
destructor-free and well-formed, so that it has a construction; every application of a symbol of
the theory that is its own normal form a normal application, so that the construction of a normal
form meets normal deduction (`Grows.ofConstruction`); and the carrier's construction laws.
`FreshRequirements` gives them. -/
structure FreshFacts (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : TheoryDeduction Sig) : Prop where
  pub : AttackerRules.pub Sig ∈ registry.rules
  ku : ∀ f (hf : Sig.isDestructor f = false), AttackerRules.kuApply Sig f hf ∈ registry.rules
  reachable : ∀ {pre : GDetailedTrace Sig} {s : GState Sig}, GSteps registry initialState pre s →
    ∀ F ∈ s, ∀ t ∈ F.terms, t.Constructible
  canonical : ∀ (g : Sig.FunSym) (args : List Sig.GTerm), D.inT g = true →
    registry.theory.normTerm (.func g args) = .func g args → D.normalApp g args = true
  /-- The carrier's construction laws, so that a theory's block can build a term it computes
  from known ones, as `KU`, from public names. -/
  laws : registry.theory.ConstructionLaws

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : TheoryDeduction Sig)
  (heads : List (TransparentHead registry))

/-- **What the run built so far keeps**: normal deduction, pairing, deconstruction at the first
argument of a commutative symbol only, and no `KD` of a term after its `KU`; with `fresh`, also
no `KD` of a term without a fresh name (the fresh-names criterion). -/
structure Kept (fresh : Bool) (dt : GDetailedTrace Sig) : Prop where
  deduction : normalDeduction D dt
  pairing : pairingCriterion registry heads dt
  commutative : CommutativeDeconstruction.criterion registry dt
  first : NoKDAfterKU dt
  freshNames : fresh = true → freshNamesCriterion dt

/-- **The block `blk` extends the run `cur`**, which ends in `t`, to `t'`: it runs from `t`, only
adds facts, logs only `KU`, has no step that some step may not follow, and the run with it
keeps what it keeps. -/
structure Grows (fresh : Bool) (cur : GDetailedTrace Sig) (t : GState Sig)
    (blk : GDetailedTrace Sig) (t' : GState Sig) : Prop where
  run : GSteps registry t blk t'
  le : t.Le t'
  kept : Kept registry D heads fresh (cur ++ blk)
  silent : ∀ st ∈ blk, ∀ a ∈ st.label, a.isKU = true
  noUnfollowed : ∀ st ∈ blk, ¬ Unfollowed D st

variable {registry D heads} {fresh : Bool}

theorem Kept.nil : Kept registry D heads fresh [] :=
  ⟨normalDeduction_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    List.Pairwise.nil, fun _ _ h => absurd h List.not_mem_nil⟩

theorem Kept.sublist {dt dt' : GDetailedTrace Sig} (h : Kept registry D heads fresh dt)
    (hs : List.Sublist dt' dt) : Kept registry D heads fresh dt' :=
  ⟨h.deduction.sublist hs, StepLocal.sublist h.pairing hs, StepLocal.sublist h.commutative hs,
    PairwiseOrdered.sublist h.first hs, fun hf => StepLocal.sublist (h.freshNames hf) hs⟩

theorem Kept.left {acc blk : GDetailedTrace Sig}
    (h : Kept registry D heads fresh (acc ++ blk)) : Kept registry D heads fresh acc :=
  h.sublist (List.sublist_append_left _ _)

/-- **Every `KD` a run that keeps the fresh-names criterion has is of a term with a fresh
name.** -/
theorem Kept.kd_freshFree {acc : GDetailedTrace Sig} {t : GState Sig}
    (h : Kept registry D heads fresh acc) (hacc : GSteps registry initialState acc t)
    (hf : fresh = true) {u : Sig.GTerm} (hu : GFact.KD u ∈ t.persistent) : u.freshFree = false := by
  obtain ⟨st, hst, hc⟩ := kdConcludedIn_iff.mp ((kd_mem_iff hacc).mp hu)
  exact h.freshNames hf st hst u hc

/-- The fresh-names criterion with one more step that concludes no `KD` without a fresh name. -/
theorem freshNames_snoc {acc : GDetailedTrace Sig} {st : GStep Sig}
    (h : fresh = true → freshNamesCriterion acc) (hst : fresh = true → KDHasFreshName st) :
    fresh = true → freshNamesCriterion (acc ++ [st]) := fun hf x hx =>
  (List.mem_append.mp hx).elim (h hf x) fun hx => by rw [List.mem_singleton.mp hx]; exact hst hf

/-- `NoKDAfterKU` with one more step: it concludes `KD` only of terms whose `KU` no step of the
run concluded. -/
theorem noKDAfterKU_snoc {acc : GDetailedTrace Sig} {st : GStep Sig} (h : NoKDAfterKU acc)
    (hkd : ∀ u, GFact.KD u ∈ st.conclusion → kuConcludedIn acc u = false) :
    NoKDAfterKU (acc ++ [st]) := by
  unfold NoKDAfterKU PairwiseOrdered
  rw [List.pairwise_append]
  refine ⟨h, List.pairwise_singleton _ _, fun a ha b hb t hka hkb => ?_⟩
  rw [List.mem_singleton.mp hb] at hkb
  have := hkd t hkb
  rw [kuConcludedIn_iff.mpr ⟨a, ha, hka⟩] at this
  cases this

/-- **`Kept` with one more step**: a step that is good for normal deduction and reads no `KD`
that an earlier deconstruction at its symbol concluded, coerces no transparent application, is
no deconstruction at the second argument of a commutative symbol, and concludes `KD` only of
terms whose `KU` the run has not, and, with `fresh`, only of terms with a fresh name. -/
theorem Kept.snoc {acc : GDetailedTrace Sig} {st : GStep Sig}
    (h : Kept registry D heads fresh acc)
    (hnd : NormalApplication D st ∧ AdmittedDeconstruction D st)
    (hnf : ∀ a ∈ acc, FollowsDeconstruction D a st)
    (hp : NoTransparentCoerce registry heads st)
    (hc : CommutativeDeconstruction.FirstArgument registry.theory.commutative st)
    (hkd : ∀ u, GFact.KD u ∈ st.conclusion → kuConcludedIn acc u = false)
    (hfr : fresh = true → KDHasFreshName st) :
    Kept registry D heads fresh (acc ++ [st]) := by
  refine ⟨normalDeduction_snoc h.deduction hnd hnf, fun x hx => ?_, fun x hx => ?_,
    noKDAfterKU_snoc h.first hkd, freshNames_snoc h.freshNames hfr⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.pairing x hx
    · rw [List.mem_singleton.mp hx]; exact hp
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.commutative x hx
    · rw [List.mem_singleton.mp hx]; exact hc

/-- `Kept` with one more step outside the theory. -/
theorem Kept.snoc_outside (hs : NotFollowsOk D)
    {acc : GDetailedTrace Sig} {st : GStep Sig} (h : Kept registry D heads fresh acc)
    (hout : OutsideTheory D st) (hp : NoTransparentCoerce registry heads st)
    (hc : CommutativeDeconstruction.FirstArgument registry.theory.commutative st)
    (hkd : ∀ u, GFact.KD u ∈ st.conclusion → kuConcludedIn acc u = false)
    (hfr : fresh = true → KDHasFreshName st) :
    Kept registry D heads fresh (acc ++ [st]) :=
  h.snoc hout.normal (fun a _ => (hout.follows hs a).2) hp hc hkd hfr

/-- A step outside the theory is no step that some step may not follow. -/
theorem _root_.Tamalean.Metatheory.OutsideTheory.not_unfollowed (hs : NotFollowsOk D)
    {st : GStep Sig} (hout : OutsideTheory D st) : ¬ Unfollowed D st := by
  rintro ⟨p, hp, hr⟩
  exact hout.2 p.1 0 (hs p hp).1.1 (hs p hp).1.2 hr

namespace Grows

theorem refl {cur : GDetailedTrace Sig} (h : Kept registry D heads fresh cur) (t : GState Sig) :
    Grows registry D heads fresh cur t [] t :=
  ⟨.refl t, .refl t, by simpa using h, fun _ h => absurd h List.not_mem_nil,
    fun _ h => absurd h List.not_mem_nil⟩

theorem trans {cur b₁ b₂ : GDetailedTrace Sig} {t t₁ t₂ : GState Sig}
    (h₁ : Grows registry D heads fresh cur t b₁ t₁)
    (h₂ : Grows registry D heads fresh (cur ++ b₁) t₁ b₂ t₂) :
    Grows registry D heads fresh cur t (b₁ ++ b₂) t₂ :=
  ⟨h₁.run.append h₂.run, h₁.le.trans h₂.le, by simpa [List.append_assoc] using h₂.kept,
    fun st hst => (List.mem_append.mp hst).elim (h₁.silent st) (h₂.silent st),
    fun st hst => (List.mem_append.mp hst).elim (h₁.noUnfollowed st) (h₂.noUnfollowed st)⟩

theorem steps {cur blk : GDetailedTrace Sig} {t t' : GState Sig}
    (h : Grows registry D heads fresh cur t blk t') (hcur : GSteps registry initialState cur t) :
    GSteps registry initialState (cur ++ blk) t' :=
  hcur.append h.run

/-- One step outside the theory, which coerces no transparent application, is no deconstruction
at the second argument of a commutative symbol, logs only `KU` and concludes `KD` only of terms
whose `KU` the run has not, and, with `fresh`, only of terms with a fresh name. -/
theorem single (hs : NotFollowsOk D)
    {cur : GDetailedTrace Sig} {t t' : GState Sig} {st : GStep Sig}
    (h : Kept registry D heads fresh cur) (htr : GTransition registry t st t') (hle : t.Le t')
    (hout : OutsideTheory D st) (hp : NoTransparentCoerce registry heads st)
    (hc : CommutativeDeconstruction.FirstArgument registry.theory.commutative st)
    (hkd : ∀ u, GFact.KD u ∈ st.conclusion → kuConcludedIn cur u = false)
    (hfr : fresh = true → KDHasFreshName st)
    (hsilent : ∀ a ∈ st.label, a.isKU = true) : Grows registry D heads fresh cur t [st] t' :=
  ⟨GSteps.single htr, hle, h.snoc_outside hs hout hp hc hkd hfr, fun x hx => by
    rw [List.mem_singleton.mp hx]; exact hsilent, fun x hx => by
    rw [List.mem_singleton.mp hx]; exact hout.not_unfollowed hs⟩


/-- **A block of steps that conclude no `KD`**, such as constructions, which coerce no
transparent application and are no deconstruction at all, extends a run that keeps what it keeps,
given normal deduction on the run with it. -/
theorem of_extends {cur blk : GDetailedTrace Sig} {t t' : GState Sig}
    (hk : Kept registry D heads fresh cur) (he : Extends registry D cur t blk t')
    (hblk : ∀ st ∈ blk, NoTransparentCoerce registry heads st ∧
      CommutativeDeconstruction.FirstArgument registry.theory.commutative st ∧
      (∀ u, GFact.KD u ∉ st.conclusion) ∧ ¬ Unfollowed D st) :
    Grows registry D heads fresh cur t blk t' := by
  refine ⟨he.run, he.le, ⟨he.criterion, fun x hx => ?_, fun x hx => ?_, ?_, fun hf x hx => ?_⟩,
    he.silent, fun st hst => (hblk st hst).2.2.2⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hk.pairing x hx
    · exact (hblk x hx).1
  · rcases List.mem_append.mp hx with hx | hx
    · exact hk.commutative x hx
    · exact (hblk x hx).2.1
  · unfold NoKDAfterKU PairwiseOrdered
    rw [List.pairwise_append]
    exact ⟨hk.first, List.pairwise_of_forall_mem_list fun a _ b hb t _ h => (hblk b hb).2.2.1 t h,
      fun a _ b hb t _ h => (hblk b hb).2.2.1 t h⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hk.freshNames hf x hx
    · exact fun u hu => absurd hu ((hblk x hx).2.2.1 u)

/-- **One step that concludes `KD` only of terms whose `KU` the run has not**, and, with `fresh`,
only of terms with a fresh name, which coerces no transparent application and is no
deconstruction at the second argument of a commutative symbol, nor one that some step may not
follow, extends a run that keeps what it keeps, given normal deduction on the run with it. -/
theorem of_extends_single {cur : GDetailedTrace Sig} {st : GStep Sig} {t t' : GState Sig}
    (hk : Kept registry D heads fresh cur) (he : Extends registry D cur t [st] t')
    (hp : NoTransparentCoerce registry heads st)
    (hc : CommutativeDeconstruction.FirstArgument registry.theory.commutative st)
    (hkd : ∀ u, GFact.KD u ∈ st.conclusion → kuConcludedIn cur u = false)
    (hfr : fresh = true → KDHasFreshName st)
    (hns : ¬ Unfollowed D st) : Grows registry D heads fresh cur t [st] t' := by
  refine ⟨he.run, he.le, ⟨he.criterion, fun x hx => ?_, fun x hx => ?_,
    noKDAfterKU_snoc hk.first hkd, freshNames_snoc hk.freshNames hfr⟩, he.silent,
    fun x hx => by rw [List.mem_singleton.mp hx]; exact hns⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hk.pairing x hx
    · rw [List.mem_singleton.mp hx]; exact hp
  · rcases List.mem_append.mp hx with hx | hx
    · exact hk.commutative x hx
    · rw [List.mem_singleton.mp hx]; exact hc

end Grows

/-- **The block `blk` extends the run `cur`**, as `Grows` says, except that it may have steps that
some step may not follow at the symbols `unfollowed` flags: a theory's block that has to cancel
part of a term the run knows only by construction (`OrderClosure.unfollowed`). -/
structure GrowsBy (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : TheoryDeduction Sig)
    (heads : List (TransparentHead registry)) (unfollowed : Sig.FunSym → Bool) (fresh : Bool)
    (cur : GDetailedTrace Sig) (t : GState Sig) (blk : GDetailedTrace Sig) (t' : GState Sig) :
    Prop where
  run : GSteps registry t blk t'
  le : t.Le t'
  kept : Kept registry D heads fresh (cur ++ blk)
  silent : ∀ st ∈ blk, ∀ a ∈ st.label, a.isKU = true
  noUnfollowed : ∀ st ∈ blk, ∀ p ∈ D.notFollows,
    st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 → unfollowed p.1 = true

/-- A block that grows the run grows it for any `unfollowed`. -/
theorem Grows.toBy {cur blk : GDetailedTrace Sig} {t t' : GState Sig}
    (h : Grows registry D heads fresh cur t blk t') (unfollowed : Sig.FunSym → Bool) :
    GrowsBy registry D heads unfollowed fresh cur t blk t' :=
  ⟨h.run, h.le, h.kept, h.silent, fun st hst p hp hr => absurd ⟨p, hp, hr⟩ (h.noUnfollowed st hst)⟩

namespace GrowsBy

variable {unfollowed : Sig.FunSym → Bool}

theorem trans {cur b₁ b₂ : GDetailedTrace Sig} {t t₁ t₂ : GState Sig}
    (h₁ : GrowsBy registry D heads unfollowed fresh cur t b₁ t₁)
    (h₂ : GrowsBy registry D heads unfollowed fresh (cur ++ b₁) t₁ b₂ t₂) :
    GrowsBy registry D heads unfollowed fresh cur t (b₁ ++ b₂) t₂ :=
  ⟨h₁.run.append h₂.run, h₁.le.trans h₂.le, by simpa [List.append_assoc] using h₂.kept,
    fun st hst => (List.mem_append.mp hst).elim (h₁.silent st) (h₂.silent st),
    fun st hst => (List.mem_append.mp hst).elim (h₁.noUnfollowed st) (h₂.noUnfollowed st)⟩

theorem steps {cur blk : GDetailedTrace Sig} {t t' : GState Sig}
    (h : GrowsBy registry D heads unfollowed fresh cur t blk t')
    (hcur : GSteps registry initialState cur t) :
    GSteps registry initialState (cur ++ blk) t' :=
  hcur.append h.run

/-- **One step that concludes `KD` only of terms whose `KU` the run has not**, and, with
`fresh`, only of terms with a fresh name, which coerces no transparent application and is no
deconstruction at the second argument of a commutative symbol, extends a run that keeps what it
keeps, as a block that may have steps that some step may not follow where `unfollowed` flags the
step's symbol, given normal deduction on the run with it. -/
theorem of_extends_single {cur : GDetailedTrace Sig} {st : GStep Sig} {t t' : GState Sig}
    (hk : Kept registry D heads fresh cur) (he : Extends registry D cur t [st] t')
    (hp : NoTransparentCoerce registry heads st)
    (hc : CommutativeDeconstruction.FirstArgument registry.theory.commutative st)
    (hkd : ∀ u, GFact.KD u ∈ st.conclusion → kuConcludedIn cur u = false)
    (hfr : fresh = true → KDHasFreshName st)
    (hu : ∀ p ∈ D.notFollows, st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 →
      unfollowed p.1 = true) :
    GrowsBy registry D heads unfollowed fresh cur t [st] t' := by
  refine ⟨he.run, he.le, ⟨he.criterion, fun x hx => ?_, fun x hx => ?_,
    noKDAfterKU_snoc hk.first hkd, freshNames_snoc hk.freshNames hfr⟩, he.silent,
    fun x hx => by rw [List.mem_singleton.mp hx]; exact hu⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hk.pairing x hx
    · rw [List.mem_singleton.mp hx]; exact hp
  · rcases List.mem_append.mp hx with hx | hx
    · exact hk.commutative x hx
    · rw [List.mem_singleton.mp hx]; exact hc

end GrowsBy

/-- **A construction** coerces no transparent application, concludes no `KD`, and is no
deconstruction. -/
theorem construction_plain {st : GStep Sig} {g : Sig.FunSym}
    (hr : st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g) :
    NoTransparentCoerce registry heads st ∧
      CommutativeDeconstruction.FirstArgument registry.theory.commutative st ∧
      (∀ u, GFact.KD u ∉ st.conclusion) ∧ ¬ Unfollowed D st := by
  refine ⟨fun hco => ?_, fun f _ hf => ?_, fun u hu => ?_, fun ⟨g', _, hg'⟩ => ?_⟩
  · rw [hco] at hr
    exact absurd hr coerce_not_construction
  · exact kdTheoryRule_ne_kuApplyRule (hf.symm.trans hr)
  · rw [construction_mem_conclusion hr] at hu
    cases hu
  · exact kdTheoryRule_ne_kuApplyRule (hg'.symm.trans hr)

/-! ## The construction of a normal form from public names -/

/-- `pub` is no deconstruction rule of a theory. -/
theorem pub_ne_kdTheoryRule {g : Sig.FunSym} {i : Nat} :
    (AttackerRules.pub Sig).rule ≠ AttackerRules.kdTheoryRule Sig g i := by
  intro h
  have := congrArg GProtocolRule.conclusions h
  simp [AttackerRules.pub, AttackerRules.kdTheoryRule] at this

/-- **A step of the construction of a normal form from public names** (`constructKU`): `pub`, or
the construction rule at an application in the normal form, which is a normal application at a
symbol of the theory (`canonical`).  It is no `coerce` and no deconstruction, concludes no `KD`,
and logs only `KU`. -/
theorem constructKU_step_facts
    (hcanon : ∀ (g : Sig.FunSym) (args : List Sig.GTerm), D.inT g = true →
      registry.theory.normTerm (.func g args) = .func g args → D.normalApp g args = true)
    {u : Sig.GTerm} (hn : registry.theory.normTerm u = u) (hwf : u.wellFormed = true) :
    ∀ st ∈ constructKU registry u,
      (NormalApplication D st ∧ AdmittedDeconstruction D st) ∧
        (∀ g i, st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig g i) ∧
        st.lawfulRule ≠ AttackerRules.coerce Sig ∧ (∀ v, GFact.KD v ∉ st.conclusion) ∧
        ∀ a ∈ st.label, a.isKU = true := by
  intro st hst
  have hcs := constructStep_of_mem registry u st hst
  refine ⟨?_, ?_, hcs.rule_ne_coerce, fun v hv => ?_, hcs.label_isKU⟩
  · rcases constructKU_steps registry u st hst with ⟨c, rfl⟩ | ⟨f, hf, args, rfl, hsub⟩
    · exact ⟨fun g _ hr => absurd hr pub_not_construction,
        fun g i _ _ hr => absurd hr pub_ne_kdTheoryRule⟩
    · refine ⟨fun g hg hr => ?_, fun g i _ _ hr => absurd hr.symm kdTheoryRule_ne_kuApplyRule⟩
      obtain rfl : f = g := kuApplyRule_inj hr
      have happ : registry.theory.normTerm (.func f args) = .func f args :=
        registry.theory.subtermNormal _ _ hn hsub
      have hlen : args.length = Sig.funArity f := by
        have := GTerm.wellFormed_of_subterm hsub hwf
        rw [GTerm.wellFormed_func, Bool.and_eq_true, beq_iff_eq] at this
        exact this.1
      have hargs : args.map registry.theory.normTerm = args := by
        conv_rhs => rw [← List.map_id args]
        exact List.map_congr_left fun a ha =>
          registry.theory.subtermNormal _ a happ (.func ha (.refl a))
      change D.normalApp f ((constructionArgs (argVal args) f).map registry.theory.normTerm) = true
      rw [constructionArgs_argVal hlen, hargs]
      exact hcanon f args hg happ
  · rcases constructKU_steps registry u st hst with ⟨c, rfl⟩ | ⟨f, hf, args, rfl, -⟩
    · exact fun g i hr => pub_ne_kdTheoryRule hr
    · exact fun g i hr => kdTheoryRule_ne_kuApplyRule hr.symm
  · obtain ⟨w, hw⟩ := hcs.conclusion_KU _ hv
    cases hw

/-- **The construction of a normal form without a fresh name extends a run under normal
deduction**, for a registry with what it needs (`FreshFacts`), when the term is destructor-free
and well-formed: it ends with its `KU`, and its steps are `pub` and normal constructions. -/
theorem _root_.Tamalean.Metatheory.Extends.ofConstruction (hF : FreshFacts registry D)
    {cur : GDetailedTrace Sig} {t : GState Sig} (hnd : normalDeduction D cur) {u : Sig.GTerm}
    (hn : registry.theory.normTerm u = u) (hff : u.freshFree = true) (hc : u.Constructible) :
    ∃ t', Extends registry D cur t (constructKU registry u) t' ∧ GFact.KU u ∈ t'.persistent := by
  obtain ⟨t', hrun, hle, hKU⟩ := constructKU_runs registry hF.pub hF.ku u hn hff hc.1 hc.2 t
  have hs := constructKU_step_facts hF.canonical hn hc.2
  refine ⟨t', ⟨hrun, hle, normalDeduction_append.mpr ⟨hnd, ⟨fun st hst => (hs st hst).1,
      List.pairwise_of_forall_mem_list fun _ _ b hb =>
        followsDeconstruction_of_not fun p _ => (hs b hb).2.1 p.2 0⟩,
      fun _ _ b hb => followsDeconstruction_of_not fun p _ => (hs b hb).2.1 p.2 0⟩,
    fun st hst => (hs st hst).2.2.2.2⟩, hKU⟩

/-- **The construction of a normal form without a fresh name extends the run**, as it does under
normal deduction (`Extends.ofConstruction`), and the run with it keeps what it keeps, since its
steps conclude no `KD`. -/
theorem Grows.ofConstruction (hF : FreshFacts registry D) {cur : GDetailedTrace Sig}
    {t : GState Sig} (hk : Kept registry D heads fresh cur) {u : Sig.GTerm}
    (hn : registry.theory.normTerm u = u) (hff : u.freshFree = true) (hc : u.Constructible) :
    ∃ t', Grows registry D heads fresh cur t (constructKU registry u) t' ∧
      GFact.KU u ∈ t'.persistent := by
  obtain ⟨t', he, hKU⟩ := Extends.ofConstruction hF hk.deduction hn hff hc
  refine ⟨t', Grows.of_extends hk he fun st hst => ?_, hKU⟩
  obtain ⟨-, hnk, hco, hkd, -⟩ := constructKU_step_facts hF.canonical hn hc.2 st hst
  exact ⟨fun h => absurd h hco, fun f _ hr => hnk f 1 hr, hkd, fun ⟨p, _, hr⟩ => hnk p.1 0 hr⟩

/-! ## The derivation of `KU` from `KD`, projecting only what is not known -/

section Derive

variable (registry heads)

mutual
/-- **The derivation of `KU t` from `KD t` after the run `cur`**, without coercing a transparent
application: a transparent application is rebuilt from its components (`kuComponents`); any
other term is coerced.  Unlike pairing's derivation (`deriveKU`), a component is projected only
when the run knows it neither as `KU` nor as `KD`, so that no `KD` of a term comes after its
`KU`; with `fresh`, a component without a fresh name is built from public names instead
(`constructKU`), so that no `KD` of such a term is concluded. -/
@[expose] def kuFromKD (fresh : Bool) (cur : GDetailedTrace Sig) : Sig.GTerm → GDetailedTrace Sig
  | .func f args =>
      match headFor registry heads f args.length with
      | some h => kuComponents fresh h args cur 0 args ++ [constructStep registry h args]
      | none => [coerceStep registry (.func f args)]
  | t => [coerceStep registry t]

/-- For the components `as` of `f(whole)`, the first of them the `i`-th: nothing where the run
has its `KU`; with `fresh`, its construction from public names where it has no fresh name; its
derivation where the run has its `KD`; and its projection and derivation otherwise. -/
@[expose] def kuComponents (fresh : Bool) (h : TransparentHead registry) (whole : List Sig.GTerm)
    (cur : GDetailedTrace Sig) : Nat → List Sig.GTerm → GDetailedTrace Sig
  | _, [] => []
  | i, a :: as =>
      (if kuConcludedIn cur a then []
        else if fresh && a.freshFree then constructKU registry a
        else if kdConcludedIn cur a then kuFromKD fresh cur a
        else projStep registry h i whole ::
          kuFromKD fresh (cur ++ [projStep registry h i whole]) a) ++
      kuComponents fresh h whole
        (cur ++ if kuConcludedIn cur a then []
          else if fresh && a.freshFree then constructKU registry a
          else if kdConcludedIn cur a then kuFromKD fresh cur a
          else projStep registry h i whole ::
            kuFromKD fresh (cur ++ [projStep registry h i whole]) a)
        (i + 1) as
end

end Derive

/-- A step of pairing's derivation is no deconstruction at the second argument of a symbol. -/
theorem _root_.Tamalean.Metatheory.DerivedStep.firstArgument {st : GStep Sig}
    (hd : DerivedStep registry heads st) (syms : List Sig.FunSym) :
    CommutativeDeconstruction.FirstArgument syms st := by
  intro f _ hr
  cases hd with
  | coerce v _ _ => exact coerce_ne_kdTheoryRule hr
  | proj h _ i hi whole =>
      have hc : (projStep registry h i whole).lawfulRule.rule.conclusions =
          [.KD (.metaVar ⟨i⟩)] := by
        simp only [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some, (h.ok'.2.2.2.2.2 i hi).2.2.1]
      have := congrArg GProtocolRule.conclusions hr
      rw [hc] at this
      simp [AttackerRules.kdTheoryRule] at this
  | construct h _ whole =>
      exact kdTheoryRule_ne_kuApplyRule (hr.symm.trans h.ok'.2.2.2.2.1)

section DeriveSpec

variable (hs : NotFollowsOk D)
  (hna : ∀ g, D.inT g = true → registry.theory.argwise g = false)
  (hco : AttackerRules.coerce Sig ∈ registry.rules)
include hs hna

/-- A step of pairing's derivation that fires extends the run, when it concludes `KD` only of
terms whose `KU` the run has not, and, with `fresh`, only of terms with a fresh name. -/
theorem grows_of_derived {cur : GDetailedTrace Sig} {t t' : GState Sig} {st : GStep Sig}
    (hk : Kept registry D heads fresh cur) (hd : DerivedStep registry heads st)
    (htr : GTransition registry t st t') (hle : t.Le t')
    (hkd : ∀ u, GFact.KD u ∈ st.conclusion → kuConcludedIn cur u = false)
    (hfr : fresh = true → KDHasFreshName st) :
    Grows registry D heads fresh cur t [st] t' :=
  Grows.single hs hk htr hle (hd.outsideTheory hna) hd.good (hd.firstArgument _) hkd hfr
    hd.label_isKU

include hco in
/-- **The derivation of `KU` from `KD` extends the run**: after a run that keeps what it keeps
and has `KD` of a normal form, the derivation ends with its `KU`.  With `fresh` the registry has
what building a term from public names needs (`hF`). -/
theorem kuFromKD_spec (hF : fresh = true → FreshFacts registry D) :
    ∀ (u : Sig.GTerm) (cur : GDetailedTrace Sig) (t : GState Sig),
    GSteps registry initialState cur t → Kept registry D heads fresh cur →
    registry.theory.normTerm u = u → GFact.KD u ∈ t.persistent →
    ∃ t', Grows registry D heads fresh cur t (kuFromKD registry heads fresh cur u) t' ∧
      GFact.KU u ∈ t'.persistent := by
  -- `coerce v`, for a term that is no transparent application
  have coerceGrows : ∀ (v : Sig.GTerm) (cur : GDetailedTrace Sig) (t : GState Sig),
      Kept registry D heads fresh cur → registry.theory.normTerm v = v →
      transparentTerm registry heads v = false → GFact.KD v ∈ t.persistent →
      ∃ t', Grows registry D heads fresh cur t [coerceStep registry v] t' ∧
        GFact.KU v ∈ t'.persistent := by
    intro v cur t hk hv hnt hKD
    obtain ⟨t', htr, hle, hKU⟩ := coerceStep_fires hco hv hKD
    refine ⟨t', grows_of_derived hs hna hk (.coerce v hv hnt) htr hle (fun u hu => ?_)
      (fun _ u hu => ?_), hKU⟩
    · rw [coerce_mem_conclusion rfl] at hu
      cases hu
    · rw [coerce_mem_conclusion rfl] at hu
      cases hu
  intro u
  induction u using GTerm.inductionOn with
  | fresh n =>
      intro cur t _ hk hn hKD
      exact coerceGrows _ cur t hk hn rfl hKD
  | const c =>
      intro cur t _ hk hn hKD
      exact coerceGrows _ cur t hk hn rfl hKD
  | func f args ih =>
      intro cur t hcur hk hn hKD
      simp only [kuFromKD]
      split
      · rename_i h hh
        obtain ⟨hmem, hf, hlen⟩ := headFor_spec registry heads hh
        subst hf
        obtain ⟨harity, harg, -, hcm, hcr, hps⟩ := h.ok'
        have hargs := args_normalized registry harg hn
        -- the components, one by one
        have key : ∀ (as : List Sig.GTerm) (i : Nat) (cur : GDetailedTrace Sig) (t : GState Sig),
            as = args.drop i → GSteps registry initialState cur t →
            Kept registry D heads fresh cur → GFact.KD (.func h.f args) ∈ t.persistent →
            ∃ t', Grows registry D heads fresh cur t
                (kuComponents registry heads fresh h args cur i as) t' ∧
              ∀ a ∈ as, GFact.KU a ∈ t'.persistent := by
          intro as
          induction as with
          | nil =>
              intro i cur t _ _ hk _
              exact ⟨t, by simpa [kuComponents] using Grows.refl hk t, by simp⟩
          | cons a as iha =>
              intro i cur t hdrop hcur hk hKDw
              have hi : i < args.length := by
                by_contra hge
                rw [List.drop_eq_nil_of_le (by omega)] at hdrop
                cases hdrop
              rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at hdrop
              obtain ⟨rfl, hrest⟩ := hdrop
              have hi' : i < h.arity := hlen ▸ hi
              have hai := hargs _ (List.getElem_mem hi)
              -- the component's block
              have hblk : ∃ t₁, Grows registry D heads fresh cur t
                  (if kuConcludedIn cur args[i] then []
                    else if fresh && args[i].freshFree then constructKU registry args[i]
                    else if kdConcludedIn cur args[i] then
                      kuFromKD registry heads fresh cur args[i]
                    else projStep registry h i args ::
                      kuFromKD registry heads fresh (cur ++ [projStep registry h i args])
                        args[i]) t₁ ∧
                  GFact.KU args[i] ∈ t₁.persistent := by
                by_cases hku : kuConcludedIn cur args[i] = true
                · rw [ite_eq_left hku]
                  exact ⟨t, Grows.refl hk t, (ku_mem_iff hcur).mpr hku⟩
                rw [ite_eq_right hku]
                by_cases hfa : (fresh && args[i].freshFree) = true
                · -- a component without a fresh name: its construction from public names
                  rw [ite_eq_left hfa]
                  rw [Bool.and_eq_true] at hfa
                  have hF' := hF hfa.1
                  have hcw : (GTerm.func h.f args).Constructible :=
                    hF'.reachable hcur _ (GState.mem_def.mpr (.inr hKDw)) _ (by simp [GFact.terms])
                  exact Grows.ofConstruction hF' hk hai hfa.2
                    (hcw.of_subterm (.func (List.getElem_mem hi) (.refl _)))
                rw [ite_eq_right hfa]
                by_cases hkd : kdConcludedIn cur args[i] = true
                · rw [ite_eq_left hkd]
                  exact ih _ (List.getElem_mem hi) cur t hcur hk hai ((kd_mem_iff hcur).mpr hkd)
                rw [ite_eq_right hkd]
                -- project the component, then derive its `KU`
                obtain ⟨hpm, hpp, hpc, _, hpsc⟩ := hps i hi'
                have hpr : (projStep registry h i args).lawfulRule = h.projs[i] := by
                  simp [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
                obtain ⟨t₁, htr₁, hle₁, hc₁⟩ := fire_available registry
                  (st := projStep registry h i args) (hpr ▸ hpm) rfl (by rw [hpr]; exact hpsc)
                  (DerivedStep.proj h hmem i hi' args).noLinearPremise
                  (by
                    intro F hF
                    rw [GStep.premise, hpr, hpp] at hF
                    simp only [List.map_cons, List.map_nil, Multiset.mem_coe,
                      List.mem_singleton] at hF
                    subst hF
                    simp only [projStep]
                    rw [evalT_KD, GTermPattern.eval_func, hlen, argPats_eval args, hn]
                    exact hKDw)
                have hconc : ∀ F ∈ (projStep registry h i args).conclusion,
                    F = GFact.KD args[i] := by
                  intro F hF
                  rw [GStep.conclusion, hpr, hpc] at hF
                  simpa [evalT_KD, projStep, argVal, GTermPattern.eval_metaVar,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hai] using hF
                have hKDa : GFact.KD args[i] ∈ t₁.persistent := by
                  refine hc₁ _ ?_ (by simp)
                  rw [GStep.conclusion, hpr, hpc]
                  simp [evalT_KD, projStep, argVal, GTermPattern.eval_metaVar,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hai]
                have g₁ := grows_of_derived hs hna hk (.proj h hmem i hi' args) htr₁ hle₁
                  (fun u hu => by
                    have := hconc _ hu
                    rw [GFact.KD.injEq] at this
                    rw [this]
                    simpa using hku)
                  (fun hf u hu => by
                    have := hconc _ hu
                    rw [GFact.KD.injEq] at this
                    rw [this]
                    simpa [hf] using hfa)
                obtain ⟨t₂, g₂, hKU⟩ := ih _ (List.getElem_mem hi) _ t₁ (g₁.steps hcur) g₁.kept
                  hai hKDa
                exact ⟨t₂, g₁.trans g₂, hKU⟩
              obtain ⟨t₁, g₁, hKU₁⟩ := hblk
              obtain ⟨t₂, g₂, hKUs⟩ := iha (i + 1) _ t₁ hrest (g₁.steps hcur) g₁.kept
                (g₁.le.2 hKDw)
              refine ⟨t₂, ?_, fun b hb => ?_⟩
              · simp only [kuComponents]
                exact g₁.trans g₂
              · rcases List.mem_cons.mp hb with rfl | hb
                · exact g₂.le.2 hKU₁
                · exact hKUs b hb
        obtain ⟨t₃, g₃, hKUs⟩ := key args 0 cur t (by simp) hcur hk hKD
        -- rebuild the application
        have hcr' : (constructStep registry h args).lawfulRule.rule =
            AttackerRules.kuApplyRule Sig h.f := hcr
        obtain ⟨t₄, htr₄, hle₄, hc₄⟩ := fire_available registry
          (st := constructStep registry h args) hcm rfl
          (by rw [hcr']; rfl)
          (DerivedStep.construct h hmem args).noLinearPremise
          (by
            intro F hF
            rw [GStep.premise, hcr'] at hF
            simp only [AttackerRules.kuApplyRule, Multiset.mem_coe, List.map_map,
              List.mem_map, List.mem_range] at hF
            obtain ⟨k, hk, rfl⟩ := hF
            have hk' : k < args.length := by omega
            simp only [Function.comp_def, evalT_KU, GTermPattern.eval_metaVar, constructStep,
              argVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
            rw [hargs _ (List.getElem_mem hk')]
            exact hKUs _ (List.getElem_mem hk'))
        have g₄ := grows_of_derived hs hna g₃.kept (.construct h hmem args) htr₄ hle₄
          (fun u hu => by
            rw [GStep.conclusion, hcr'] at hu
            simp [AttackerRules.kuApplyRule] at hu)
          (fun _ u hu => by
            rw [GStep.conclusion, hcr'] at hu
            simp [AttackerRules.kuApplyRule] at hu)
        refine ⟨t₄, g₃.trans g₄, hc₄ _ ?_ (by simp)⟩
        rw [GStep.conclusion, hcr']
        simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
          List.mem_singleton, evalT_KU, GTermPattern.eval_func, GFact.KU.injEq]
        have : ((List.range (Sig.funArity h.f)).map fun i => GTermPattern.metaVar ⟨i⟩).map
            (GTerm.eval · (argVal args)) = args := by
          rw [harity, hlen]
          exact argPats_eval args
        simp only [constructStep] at this ⊢
        rw [this, hn]
      · rename_i hh
        exact coerceGrows _ cur t hk hn (by simp [transparentTerm, hh]) hKD

end DeriveSpec

/-! ## The knowledge steps of a split registry -/

section Split

variable {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
  {ps : List (GLawfulProtocolRule Sig)} {thys unions : List Sig.FunSym}
  (hs : ProtocolSplit registry axioms ps thys unions)
include hs

/-- **A step that concludes `KD` concludes it alone, and logs nothing**: `irecv`, a destruction,
a deconstruction at a theory or a union symbol. -/
theorem kd_step_shape {st : GStep Sig} (hmem : st.lawfulRule ∈ registry.rules) {u : Sig.GTerm}
    (hC : GFact.KD u ∈ st.conclusion) :
    st.lawfulRule.rule.actions = [] ∧ ∃ p, st.lawfulRule.rule.conclusions = [.KD p] := by
  rcases kd_producer hs hmem hC with h | ⟨ax, -, h⟩ | ⟨ax, -, d, -, h⟩ | ⟨f, -, -, i, -, h⟩ |
    ⟨v, -, -, -, h⟩
  · rw [h]; exact ⟨rfl, _, rfl⟩
  · rw [h]; exact ⟨rfl, _, rfl⟩
  · rw [h]; exact ⟨rfl, _, rfl⟩
  · rw [h]; exact ⟨rfl, _, rfl⟩
  · rw [h]; exact ⟨rfl, _, rfl⟩

/-- **A step that concludes `KU` concludes it alone, and logs it**: `coerce`, `pub`,
`gen_fresh`, a construction. -/
theorem ku_step_shape {st : GStep Sig} (hmem : st.lawfulRule ∈ registry.rules) {u : Sig.GTerm}
    (hC : GFact.KU u ∈ st.conclusion) :
    ∃ p, st.lawfulRule.rule.conclusions = [.KU p] ∧ st.lawfulRule.rule.actions = [.KU p] := by
  rcases ku_producer hs hmem hC with h | h | h | ⟨f, -, h⟩
  · rw [h]; exact ⟨_, rfl, rfl⟩
  · rw [h]; exact ⟨_, rfl, rfl⟩
  · rw [h]; exact ⟨_, rfl, rfl⟩
  · rw [h]; exact ⟨_, rfl, rfl⟩

/-- The rules of a split registry that conclude `KU` conclude it alone, and log it. -/
theorem kuShape_of_split : KUShape registry := by
  intro lr hmem hku
  obtain ⟨C, hC, hk⟩ := List.any_eq_true.mp hku
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hk
  rw [kuArg?_eq_some] at hp
  subst hp
  exact ku_step_shape hs (st := ⟨lr, fun _ => .fresh 0, registry.theory⟩) hmem
    (GStep.mem_conclusion.mpr ⟨_, hC, DeconstructionFirst.evalT_KU' p⟩)

/-- The rules of a split registry that conclude `KD` log nothing. -/
theorem kdSilent_of_split :
    ∀ lr ∈ registry.rules, concludesKD lr.rule = true → lr.rule.actions = [] := by
  intro lr hmem hkd
  obtain ⟨C, hC, hk⟩ := List.any_eq_true.mp hkd
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hk
  rw [kdArg?_eq_some] at hp
  subst hp
  exact (kd_step_shape hs (st := ⟨lr, fun _ => .fresh 0, registry.theory⟩) hmem
    (GStep.mem_conclusion.mpr ⟨_, hC, DeconstructionFirst.evalT_KD' p⟩)).1

end Split

/-- What a deconstruction at a theory symbol reads: `KD` of its argument at its position, `KU`
of the others. -/
theorem deconstruction_premise_cases {st : GStep Sig} {g : Sig.FunSym} {i : Nat}
    (hr : st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i) {f : GFact Sig}
    (hf : f ∈ st.premise) :
    ∃ k < Sig.funArity g, f = if k = i then GFact.KD (st.theory.normTerm (st.valuation ⟨k⟩))
      else GFact.KU (st.theory.normTerm (st.valuation ⟨k⟩)) := by
  rw [GStep.premise, hr] at hf
  simp only [AttackerRules.kdTheoryRule, List.map_map, Multiset.mem_coe, List.mem_map,
    List.mem_range, Function.comp_def] at hf
  obtain ⟨k, hk, rfl⟩ := hf
  refine ⟨k, hk, ?_⟩
  split <;> simp [evalT_KD, evalT_KU]

/-! ## The relation between the two runs -/

/-- **The state `t` of the new run answers the state `s` of the original one, keeping `KU`**: it
has at least the linear facts, every persistent fact that is no `KD`, and each `KD` fact as `KD`
or as `KU`. -/
def AnswersKU (s t : GState Sig) : Prop :=
  s.linear ≤ t.linear ∧ (∀ f ∈ s.persistent, f.isKD = false → f ∈ t.persistent) ∧
    ∀ u, GFact.KD u ∈ s.persistent → GFact.KD u ∈ t.persistent ∨ GFact.KU u ∈ t.persistent

namespace AnswersKU

theorem refl (s : GState Sig) : AnswersKU s s :=
  ⟨le_rfl, fun _ h _ => h, fun _ h => .inl h⟩

/-- A state that offers more answers what the smaller one answers. -/
theorem mono {s t t' : GState Sig} (h : AnswersKU s t) (hle : t.Le t') : AnswersKU s t' :=
  ⟨le_trans h.1 hle.1, fun f hf hk => hle.2 (h.2.1 f hf hk),
    fun u hu => (h.2.2 u hu).imp (fun h => hle.2 h) (fun h => hle.2 h)⟩

/-- **A step that concludes only knowledge is answered by any run** after which its `KU`
conclusions are there as `KU`, and its `KD` conclusions as `KD` or `KU`. -/
theorem of_conclusions {s s' t t' : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (ha : AnswersKU s t) (hle : t.Le t')
    (hc : ∀ f ∈ st.conclusion, (∃ u, f = GFact.KU u ∧ GFact.KU u ∈ t'.persistent) ∨
      ∃ u, f = GFact.KD u ∧ (GFact.KD u ∈ t'.persistent ∨ GFact.KU u ∈ t'.persistent)) :
    AnswersKU s' t' := by
  have ha' := ha.mono hle
  cases hst with
  | mk _ frame _ _ _ _ =>
    have hlin : filterLinear st.conclusion = 0 :=
      Multiset.filter_eq_nil.mpr fun f hf => by
        rcases hc f hf with ⟨u, rfl, -⟩ | ⟨u, rfl, -⟩ <;> simp
    refine ⟨?_, fun f hf hk => ?_, fun u hu => ?_⟩
    · simp only [hlin, Multiset.add_zero]
      exact le_trans (Multiset.le_add_right _ _) ha'.1
    · rcases Finset.mem_union.mp hf with hf | hf
      · exact ha'.2.1 f hf hk
      · simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
        rcases hc f hf.1 with ⟨u, rfl, h⟩ | ⟨u, rfl, -⟩
        · exact h
        · cases hk
    · rcases Finset.mem_union.mp hu with hu | hu
      · exact ha'.2.2 u hu
      · simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hu
        rcases hc _ hu.1 with ⟨u', h, -⟩ | ⟨u', h, h'⟩
        · cases h
        · rw [GFact.KD.injEq] at h
          subst h
          exact h'

/-- **The same step answers a step** in a state that has its persistent premises. -/
theorem same_step {s s' t : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (ha : AnswersKU s t)
    (hpers : ∀ f ∈ st.premise, f.isPersistent = true → f ∈ t.persistent) :
    ∃ t', GTransition registry t st t' ∧ AnswersKU s' t' := by
  cases hst with
  | mk _ frame hmem htheory hside _ =>
    obtain ⟨hl, hp, hk⟩ := ha
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 hl
    refine ⟨⟨frame.linear + u + filterLinear st.conclusion,
      t.persistent ∪ filterPersistent st.conclusion⟩, ?_, ?_, fun f hf h₁ => ?_,
      fun v hv => ?_⟩
    · refine GTransition.mk' st ⟨frame.linear + u, t.persistent⟩ hmem htheory hside ?_ ?_ rfl
      · intro f hf
        simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
        exact hpers f hf.1 hf.2
      · cases t
        simp only at hu ⊢
        rw [hu, Multiset.add_assoc, Multiset.add_comm (filterLinear _) u, ← Multiset.add_assoc]
    · refine Multiset.le_iff_exists_add.2 ⟨u, ?_⟩
      simp only
      rw [Multiset.add_assoc, Multiset.add_comm u, ← Multiset.add_assoc]
    · rcases Finset.mem_union.mp hf with hf | hf
      · exact Finset.mem_union_left _ (hp f hf h₁)
      · exact Finset.mem_union_right _ hf
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact (hk v hv).imp (fun h => Finset.mem_union_left _ h) (fun h => Finset.mem_union_left _ h)
      · exact .inl (Finset.mem_union_right _ hv)

/-- The same step answers a step whose `KD` premises the new run has. -/
theorem same_step_kd {s s' t : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (ha : AnswersKU s t)
    (hkd : ∀ u, GFact.KD u ∈ st.premise → GFact.KD u ∈ t.persistent) :
    ∃ t', GTransition registry t st t' ∧ AnswersKU s' t' :=
  ha.same_step hst fun f hf hp => by
    cases f with
    | KD u => exact hkd u hf
    | KU u => exact ha.2.1 _ (hst.persistent_premise hf hp) rfl
    | K _ | ProtoFact _ _ => exact ha.2.1 _ (hst.persistent_premise hf hp) rfl
    | In _ | Out _ | Fr _ => simp at hp

end AnswersKU

/-! ## What a theory supplies -/

/-- What `OrderClosure.spec` states of the block `block`. -/
abbrev OrderClosure.Spec (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : TheoryDeduction Sig)
    (heads : List (TransparentHead registry)) (unfollowed : Sig.FunSym → Bool)
    (forbidden : GStep Sig → Bool)
    (block : Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig) : Prop :=
  ∀ {fresh : Bool} {acc : GDetailedTrace Sig} {t : GState Sig} {st : GStep Sig}
    {g : Sig.FunSym} {i : Nat}, (fresh = true → FreshFacts registry D) →
    GSteps registry initialState acc t → Kept registry D heads fresh acc → DerivedOnce acc →
    st.theory = registry.theory → D.inT g = true → i < Sig.funArity g →
    st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i → AdmittedDeconstruction D st →
    (∀ k < Sig.funArity g, k ≠ i →
      GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ t.persistent) →
    (GFact.KU (registry.theory.normTerm (st.valuation ⟨i⟩)) ∈ t.persistent ∧
        GFact.KD (registry.theory.normTerm (st.valuation ⟨i⟩)) ∉ t.persistent) ∨
      ((∃ p ∈ D.notFollows, p.2 = g ∧ unfollowed p.1 = true) ∧
        Known t (registry.theory.normTerm (st.valuation ⟨i⟩))) ∨
      (fresh = true ∧ forbidden st = true ∧
        GFact.KD (registry.theory.normTerm (st.valuation ⟨i⟩)) ∈ t.persistent) →
    ¬ Known t (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) →
    ∃ t', GrowsBy registry D heads unfollowed fresh acc t (block fresh acc st) t' ∧
      GFact.KU (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) ∈
        t'.persistent

/-- **What a theory supplies for deconstruction before construction**: for a deconstruction at
a theory symbol whose `KD` premise the new run has only as `KU`, a block of steps after which the
run has `KU` of what the step concludes `KD` of.  On the traces the earlier criteria keep the
step is admitted; its other premises the run has as `KU`; and what it concludes the run does not
know yet.  The block takes the flag `fresh`: with it, the run keeps the fresh-names criterion,
and the registry has what building a term from public names needs (`FreshFacts`).

A block may have steps that some step may not follow (`Unfollowed`) at the symbols `unfollowed`
flags: under xor, a sum the run knows only by construction is cancelled against a key by
`d_xor_0` on a term the run has as `KD`.  The run then has such steps that the original trace has
not, and one of them may conclude the `KD` premise of a later step of the trace that may not
follow it; the first pass hands that step to the block too, with its premise known.

A theory may also name deconstructions it **forbids** (`forbidden`): steps the attacker could
replace by constructions, which a criterion rules out (`ForbiddenDeconstruction.criterion`; under
Diffie–Hellman, Tamarin's forbidden exponentiation).  With fresh names, the first pass hands such
a step to the block even where the run has its `KD` premise, and the block makes what it
concludes known as `KU`.  A forbidden step is one that some step may not follow at a symbol
that is not flagged, so a block has no forbidden step.  With them the theory gives the forbidden
patterns that read the condition off a refutation context (`patterns`).  None by default. -/
structure OrderClosure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : TheoryDeduction Sig)
    (heads : List (TransparentHead registry)) where
  /-- The symbols at which the blocks may have steps that some step may not follow. -/
  unfollowed : Sig.FunSym → Bool := constFalse
  /-- The deconstructions the theory forbids. -/
  forbidden : GStep Sig → Bool := constFalse
  /-- A forbidden step is one that some step may not follow, at a symbol `unfollowed` does not
  flag. -/
  forbidden_unfollowed : ∀ st, forbidden st = true → ∃ p ∈ D.notFollows,
    st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 ∧ unfollowed p.1 = false := by
    intro _ h; simp at h
  /-- The forbidden patterns that read the forbidden steps off a context. -/
  patterns : List (ForbiddenPattern registry fun dt =>
    freshNamesCriterion dt ∧ ∀ st ∈ dt, forbidden st = false) := []
  /-- A block exists, with `Spec`. -/
  exists_block : ∃ block : Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig,
    OrderClosure.Spec registry D heads unfollowed forbidden block

/-- The block, from the flag, the run so far and the step, chosen (`exists_block`). -/
noncomputable def OrderClosure.block {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : TheoryDeduction Sig}
    {heads : List (TransparentHead registry)}
    (c : OrderClosure registry D heads) :
    Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig :=
  Classical.choose c.exists_block

/-- What `OrderClosure.block` does. -/
theorem OrderClosure.spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : TheoryDeduction Sig}
    {heads : List (TransparentHead registry)}
    (c : OrderClosure registry D heads) :
    OrderClosure.Spec registry D heads c.unfollowed c.forbidden c.block :=
  Classical.choose_spec c.exists_block

/-- A forbidden step is one that some step may not follow. -/
theorem OrderClosure.unfollowed_of_forbidden {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {D : TheoryDeduction Sig} {heads : List (TransparentHead registry)}
    (c : OrderClosure registry D heads) {st : GStep Sig} (h : c.forbidden st = true) :
    Unfollowed D st :=
  let ⟨p, hp, hr, _⟩ := c.forbidden_unfollowed st h
  ⟨p, hp, hr⟩

/-! ## The first pass: the answer of a step -/

section Answer

variable (registry)

/-- **The step may be left out**: it logs only `KU`, the run has `KU` of every term it concludes
`KU` of, and knows every term it concludes `KD` of. -/
@[expose] def skippableKU (acc : GDetailedTrace Sig) (st : GStep Sig) : Bool :=
  st.lawfulRule.rule.actions.all (·.isKU) &&
    st.lawfulRule.rule.conclusions.all fun C =>
      match C with
      | .KU p => kuConcludedIn acc (registry.theory.normTerm (p.eval st.valuation))
      | .KD p => knownIn acc (registry.theory.normTerm (p.eval st.valuation))
      | _ => false

/-- The term a step concludes `KD` of, when it has no fresh name. -/
@[expose] def freshFreeKD? (st : GStep Sig) : Option Sig.GTerm :=
  st.lawfulRule.rule.conclusions.findSome? fun C => match C with
    | .KD p =>
        if (st.theory.normTerm (p.eval st.valuation)).freshFree then
          some (st.theory.normTerm (p.eval st.valuation))
        else none
    | _ => none

/-- With `fresh`, the term a step concludes `KD` of, when it has no fresh name. -/
@[expose] def freshKD? (fresh : Bool) (st : GStep Sig) : Option Sig.GTerm :=
  if fresh then freshFreeKD? st else none

/-- **A deconstruction of the run at the first argument of a symbol that `g` does not follow
concluded `KD u`**, where `i` is the first argument: a step at the `i`-th argument of `g` that
reads `KD u` may not follow it. -/
@[expose] def kdByUnfollowed (notFollows : List (Sig.FunSym × Sig.FunSym)) (g : Sig.FunSym)
    (i : Nat) (acc : GDetailedTrace Sig) (u : Sig.GTerm) : Bool :=
  i == 0 && notFollows.any fun p => decide (p.2 = g) &&
    acc.any fun a => decide (a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0) &&
      decide (GFact.KD u ∈ a.conclusion)

/-- **What answers a step of the original trace**, from the new run `acc` built so far, for the
theory symbols `inT`, the pairs `notFollows` at which a symbol does not follow another and the
theory's block: nothing for a step that may be left out; with `fresh`, the construction from
public names of a term without a fresh name the step concludes `KD` of; for a deconstruction at a
theory symbol, the step where the run has its `KD` premise, no step of the run that it may not
follow concluded it, and, with `fresh`, the theory does not forbid it (`forbidden`), and the
theory's block otherwise; for a destruction, the step where the run has its carrier as `KD` and
the walk down the carrier otherwise; the step itself for any other. -/
@[expose] def answerWith (fresh : Bool) (inT : Sig.FunSym → Bool) (notFollows : List (Sig.FunSym × Sig.FunSym))
    (forbidden : GStep Sig → Bool)
    (block : Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig)
    (acc : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  if skippableKU registry acc st then []
  else
    match freshKD? fresh st with
    | some u => constructKU registry u
    | none =>
        match theoryDeconstruction? inT st.lawfulRule.rule with
        | some (g, i) =>
            if kdConcludedIn acc (registry.theory.normTerm (st.valuation ⟨i⟩)) &&
                !kdByUnfollowed notFollows g i acc (registry.theory.normTerm (st.valuation ⟨i⟩)) &&
                !(fresh && forbidden st) then [st]
            else block fresh acc st
        | none =>
            match destruction? st.lawfulRule.rule with
            | some (c, keys, ρ) =>
                if kdConcludedIn acc (registry.theory.normTerm (c.eval st.valuation)) then [st]
                else
                  match rebaseOnto registry acc st.valuation ρ walkFuel c keys with
                  | some lr => [{ st with lawfulRule := lr }]
                  | none => []
            | none => [st]

/-- **The first pass, as a function**: a fold over the trace that keeps the new run built so
far; each step's answer is appended without the steps that would derive known knowledge again
(`appendNew`). -/
@[expose] def simulateWith (fresh : Bool) (inT : Sig.FunSym → Bool) (notFollows : List (Sig.FunSym × Sig.FunSym))
    (forbidden : GStep Sig → Bool)
    (block : Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig)
    (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.foldl (fun acc st =>
    appendNew acc (answerWith registry fresh inT notFollows forbidden block acc st)) []

variable {registry}

theorem simulateWith_snoc {fresh : Bool} {inT : Sig.FunSym → Bool} {notFollows : List (Sig.FunSym × Sig.FunSym)}
    {forbidden : GStep Sig → Bool}
    {block : Bool → GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig} (dt : GDetailedTrace Sig)
    (st : GStep Sig) :
    simulateWith registry fresh inT notFollows forbidden block (dt ++ [st]) =
      appendNew (simulateWith registry fresh inT notFollows forbidden block dt)
        (answerWith registry fresh inT notFollows forbidden block
          (simulateWith registry fresh inT notFollows forbidden block dt) st) := by
  simp [simulateWith, List.foldl_append]

/-- What `kdByUnfollowed` finds. -/
theorem kdByUnfollowed_iff {notFollows : List (Sig.FunSym × Sig.FunSym)} {g : Sig.FunSym}
    {i : Nat} {acc : GDetailedTrace Sig} {u : Sig.GTerm} :
    kdByUnfollowed notFollows g i acc u = true ↔ i = 0 ∧ ∃ p ∈ notFollows, p.2 = g ∧
      ∃ a ∈ acc, a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 ∧
        GFact.KD u ∈ a.conclusion := by
  simp [kdByUnfollowed]

/-- A step for which `freshFreeKD?` finds nothing concludes `KD` only of terms with a fresh
name. -/
theorem freshFreeKD?_eq_none {st : GStep Sig} (h : freshFreeKD? st = none) :
    KDHasFreshName st := by
  intro u hu
  obtain ⟨C, hC, hev⟩ := GStep.mem_conclusion.mp hu
  have hn := List.findSome?_eq_none_iff.mp h C hC
  cases C with
  | KD p =>
      rw [evalT_KD, GFact.KD.injEq] at hev
      subst hev
      simp only at hn
      split at hn
      · cases hn
      · rename_i hff
        simpa using hff
  | KU _ | K _ | In _ | Out _ | Fr _ | ProtoFact _ _ => simp [evalT_KU, evalT_In, evalT_Out, evalT_Fr,
      evalT_ProtoFact] at hev

/-- What `freshFreeKD?` finds the step concludes `KD` of, and it has no fresh name. -/
theorem freshFreeKD?_eq_some {st : GStep Sig} {u : Sig.GTerm} (h : freshFreeKD? st = some u) :
    GFact.KD u ∈ st.conclusion ∧ u.freshFree = true := by
  obtain ⟨C, hC, hn⟩ := List.exists_of_findSome?_eq_some h
  cases C with
  | KD p =>
      simp only at hn
      split at hn
      · rename_i hff
        cases hn
        exact ⟨GStep.mem_conclusion.mpr ⟨_, hC, by rw [evalT_KD]⟩, hff⟩
      · cases hn
  | KU _ | K _ | In _ | Out _ | Fr _ | ProtoFact _ _ => simp at hn

/-- A step concludes `KD` only of terms with a fresh name exactly when `freshFreeKD?` finds
nothing. -/
theorem kdHasFreshName_iff {st : GStep Sig} : KDHasFreshName st ↔ freshFreeKD? st = none := by
  refine ⟨fun h => ?_, freshFreeKD?_eq_none⟩
  cases hk : freshFreeKD? st with
  | none => rfl
  | some u =>
      obtain ⟨hu, hff⟩ := freshFreeKD?_eq_some hk
      rw [h u hu] at hff
      cases hff

instance (st : GStep Sig) : Decidable (KDHasFreshName st) :=
  decidable_of_iff _ kdHasFreshName_iff.symm

/-- The fresh-names criterion is decidable. -/
instance (dt : GDetailedTrace Sig) : Decidable (freshNamesCriterion dt) := by
  unfold freshNamesCriterion StepLocal
  infer_instance

/-- Without `fresh` nothing is found. -/
@[simp] theorem freshKD?_false (st : GStep Sig) : freshKD? false st = none := rfl

/-- What `freshKD?` finds nothing for concludes, with `fresh`, `KD` only of terms with a fresh
name. -/
theorem freshKD?_eq_none {fresh : Bool} {st : GStep Sig} (h : freshKD? fresh st = none) :
    fresh = true → KDHasFreshName st := by
  intro hf
  subst hf
  exact freshFreeKD?_eq_none h

/-- What `skippableKU` says of a step of the registry's theory. -/
theorem skippableKU_iff {acc : GDetailedTrace Sig} {st : GStep Sig}
    (hth : st.theory = registry.theory) :
    skippableKU registry acc st = true ↔ (∀ a ∈ st.label, a.isKU = true) ∧
      ∀ f ∈ st.conclusion, (∃ u, f = GFact.KU u ∧ kuConcludedIn acc u = true) ∨
        ∃ u, f = GFact.KD u ∧ knownIn acc u = true := by
  have hC : ∀ C : GFactPattern Sig,
      (match C with
        | .KU p => kuConcludedIn acc (registry.theory.normTerm (p.eval st.valuation))
        | .KD p => knownIn acc (registry.theory.normTerm (p.eval st.valuation))
        | _ => false) = true ↔
      (∃ u, C.evalT st.theory st.valuation = GFact.KU u ∧ kuConcludedIn acc u = true) ∨
        ∃ u, C.evalT st.theory st.valuation = GFact.KD u ∧ knownIn acc u = true := by
    intro C
    rw [hth]
    cases C <;> simp [evalT_KU, evalT_KD, evalT_In, evalT_Out, evalT_Fr, evalT_ProtoFact]
  simp only [skippableKU, Bool.and_eq_true, List.all_eq_true, GStep.label, GStep.conclusion,
    Multiset.mem_coe, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    GActionPattern.evalT_isKU]
  exact and_congr Iff.rfl (forall₂_congr fun C _ => hC C)

variable (hr : NormalDeduction.Requirements registry)
  (hcd : CommutativeDeconstruction.Requirements registry)
  (hcomm : ∀ f ∈ registry.theory.commutative, hr.deduction.inT f = true)
  (cl : OrderClosure registry hr.deduction heads)

include hr hcd hcomm in
/-- **The answer of a step simulates it**: it runs from the new run's state to one that answers
the state the step leads to, the new run with it keeps what it keeps, it has the step's labels
apart from `KU` actions, and its steps that some step may not follow are the step, or are at a
symbol where the theory's blocks have such steps.  The input trace, of which the step and the steps
`pre` before it are a prefix, meets normal deduction, and the step coerces no transparent
application and is no deconstruction at the second argument of a commutative symbol.  With
`fresh` the registry has what building a term from public names needs (`hF`).  The requirements
have no union symbol (`hnu`). -/
theorem answer_spec {fresh : Bool} (hF : fresh = true → FreshFacts registry hr.deduction)
    (hnu : hr.unions = [])
    {pre acc : GDetailedTrace Sig} {s s' t : GState Sig} {st : GStep Sig}
    (hpre : GSteps registry initialState pre s)
    (hacc : GSteps registry initialState acc t) (hk : Kept registry hr.deduction heads fresh acc)
    (honce : DerivedOnce acc)
    (hfrom : ∀ a ∈ acc, ∀ p ∈ hr.deduction.notFollows,
      a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 → a ∈ pre ∨ cl.unfollowed p.1 = true)
    (hnd : normalDeduction hr.deduction (pre ++ [st]))
    (hp : NoTransparentCoerce registry heads st)
    (hc : CommutativeDeconstruction.FirstArgument registry.theory.commutative st)
    (hst : GTransition registry s st s') (ha : AnswersKU s t) :
    ∃ t', GSteps registry t
        (answerWith registry fresh hr.deduction.inT hr.deduction.notFollows cl.forbidden cl.block
          acc st) t' ∧
      AnswersKU s' t' ∧
      Kept registry hr.deduction heads fresh
        (acc ++ answerWith registry fresh hr.deduction.inT hr.deduction.notFollows cl.forbidden
          cl.block acc st) ∧
      (answerWith registry fresh hr.deduction.inT hr.deduction.notFollows cl.forbidden cl.block
          acc st).kuFreeLabels = GDetailedTrace.kuFreeLabels [st] ∧
      ∀ a ∈ answerWith registry fresh hr.deduction.inT hr.deduction.notFollows cl.forbidden cl.block
          acc st, ∀ p ∈ hr.deduction.notFollows,
        a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 →
          (a = st ∧ (fresh && cl.forbidden st) = false) ∨ cl.unfollowed p.1 = true := by
  have hth : st.theory = registry.theory := hst.theory_eq
  have hmem := hst.rule_mem
  obtain ⟨axioms, ps, thys, unions, hsplit⟩ := hr.split
  have hsg : NotFollowsOk hr.deduction := hr.notFollows_spec
  obtain ⟨-, hstnd, hpreFollows⟩ := normalDeduction_append.mp hnd
  have hstgood := normalDeduction_singleton.mp hstnd
  -- a step that is no deconstruction at a symbol that does not follow another follows every step
  have hfollowsNot : (∀ p ∈ hr.deduction.notFollows,
      st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig p.2 0) →
      ∀ a ∈ acc, FollowsDeconstruction hr.deduction a st :=
    fun h _ _ p hp _ hrb => absurd hrb (h p hp)
  -- the step itself, where the new run has its `KD` premises
  have keepSt : (∀ a ∈ acc, FollowsDeconstruction hr.deduction a st) →
      (fresh = true → KDHasFreshName st) →
      (∀ u, GFact.KD u ∈ st.premise → GFact.KD u ∈ t.persistent) →
      (∀ u, GFact.KD u ∈ st.conclusion → kuConcludedIn acc u = false) →
      (Unfollowed hr.deduction st → (fresh && cl.forbidden st) = false) →
      ∃ t', GSteps registry t [st] t' ∧ AnswersKU s' t' ∧
        Kept registry hr.deduction heads fresh (acc ++ [st]) ∧
        GDetailedTrace.kuFreeLabels [st] = GDetailedTrace.kuFreeLabels [st] ∧
        ∀ a ∈ [st], ∀ p ∈ hr.deduction.notFollows,
          a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 →
            (a = st ∧ (fresh && cl.forbidden st) = false) ∨ cl.unfollowed p.1 = true := by
    intro hfollowsAcc hfr hkdp hkdc hforb
    obtain ⟨t', htr, ha'⟩ := ha.same_step_kd hst hkdp
    exact ⟨t', GSteps.single htr, ha', hk.snoc hstgood hfollowsAcc hp hc hkdc hfr, rfl,
      fun a ha p hp hra => by
        rw [List.mem_singleton.mp ha] at hra ⊢
        exact .inl ⟨rfl, hforb ⟨p, hp, hra⟩⟩⟩
  -- a step that is no deconstruction at a theory symbol is no step some step may not follow
  have notUnfollowed : theoryDeconstruction? hr.deduction.inT st.lawfulRule.rule = none →
      ¬ Unfollowed hr.deduction st := by
    intro htd ⟨p, hp, hrg⟩
    have := theoryDeconstruction?_isSome (hsg p hp).1.1 (hsg p hp).1.2 hrg
    rw [htd] at this
    cases this
  unfold answerWith
  by_cases hskip : skippableKU registry acc st = true
  · -- left out: what it concludes is there
    rw [ite_eq_left hskip]
    obtain ⟨hlab, hconc⟩ := (skippableKU_iff hth).mp hskip
    refine ⟨t, .refl t, ha.of_conclusions hst (.refl t) fun f hf => ?_, by simpa using hk,
      (GDetailedTrace.kuFreeLabels_singleton_eq_nil hlab).symm,
      fun a ha => absurd ha List.not_mem_nil⟩
    rcases hconc f hf with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
    · exact .inl ⟨u, rfl, (ku_mem_iff hacc).mpr hu⟩
    · refine .inr ⟨u, rfl, ?_⟩
      rcases (known_iff hacc).mpr hu with h | h
      · exact .inr h
      · exact .inl h
  rw [ite_eq_right hskip]
  -- the new run knows nothing the step concludes
  have hkdNew : ∀ u, GFact.KD u ∈ st.conclusion → ¬ Known t u := by
    intro u hu hkn
    obtain ⟨hact, p, hcs⟩ := kd_step_shape hsplit hmem hu
    refine hskip ((skippableKU_iff hth).mpr ⟨fun a ha' => ?_, fun f hf =>
      .inr ⟨u, ?_, (known_iff hacc).mp hkn⟩⟩)
    · rw [GStep.label, hact] at ha'; simp at ha'
    · rw [DeconstructionFirst.mem_conclusion_of_eq hcs] at hf hu
      rw [hf, hu]
  have hkdFirst : ∀ u, GFact.KD u ∈ st.conclusion → kuConcludedIn acc u = false := by
    intro u hu
    cases h : kuConcludedIn acc u with
    | false => rfl
    | true => exact absurd (.inl ((ku_mem_iff hacc).mpr h)) (hkdNew u hu)
  have hkuNew : ∀ u, GFact.KU u ∈ st.conclusion → GFact.KU u ∉ t.persistent := by
    intro u hu hkn
    obtain ⟨p, hcs, hact⟩ := ku_step_shape hsplit hmem hu
    refine hskip ((skippableKU_iff hth).mpr ⟨fun a ha' => ?_, fun f hf =>
      .inl ⟨u, ?_, (ku_mem_iff hacc).mp hkn⟩⟩)
    · obtain ⟨A, hA, rfl⟩ := GStep.mem_label.mp ha'
      rw [hact, List.mem_singleton] at hA
      subst hA
      rw [GActionPattern.evalT_isKU]
      rfl
    · rw [DeconstructionFirst.mem_conclusion_of_eq hcs] at hf hu
      rw [hf, hu]
  cases hfk : freshKD? fresh st
  case some u =>
    -- with fresh names, a `KD` of a term without one: its construction from public names
    simp only []
    have hf : fresh = true := by
      cases fresh
      · simp at hfk
      · rfl
    have hfu : freshFreeKD? st = some u := by rw [hf] at hfk; exact hfk
    obtain ⟨hKDu, hffu⟩ := freshFreeKD?_eq_some hfu
    obtain ⟨hact, p, hcs⟩ := kd_step_shape hsplit hmem hKDu
    -- the term is in a state of the original run: a normal form the construction rules build
    have hs' : GSteps registry initialState (pre ++ [st]) s' := hpre.ext hst
    have hKDs' : GFact.KD u ∈ s'.persistent := hst.concluded_mem hKDu rfl
    have hnu : registry.theory.normTerm u = u := Known.normal hs' (.inr hKDs')
    have hcu : u.Constructible :=
      (hF hf).reachable hs' _ (GState.mem_def.mpr (.inr hKDs')) u (by simp [GFact.terms])
    obtain ⟨t', gr, hKU⟩ := Grows.ofConstruction (hF hf) (t := t) hk hnu hffu hcu
    refine ⟨t', gr.run, ha.of_conclusions hst gr.le fun f hf' => ?_, gr.kept, ?_,
      fun a ha' p hp hra => absurd ⟨p, hp, hra⟩ (gr.noUnfollowed a ha')⟩
    · have heq : f = GFact.KD u := by
        rw [DeconstructionFirst.mem_conclusion_of_eq hcs] at hf' hKDu
        rw [hf', hKDu]
      exact .inr ⟨u, heq, .inr hKU⟩
    · rw [GDetailedTrace.kuFreeLabels_eq_nil_of_ku gr.silent,
        GDetailedTrace.kuFreeLabels_singleton_eq_nil fun a ha' => by
          rw [GStep.label, hact] at ha'; simp at ha']
  simp only []
  have hfr := freshKD?_eq_none hfk
  cases htd : theoryDeconstruction? hr.deduction.inT st.lawfulRule.rule with
  | some gi =>
      -- a deconstruction at a theory symbol
      obtain ⟨g, i⟩ := gi
      obtain ⟨hg, hi, hrule⟩ := theoryDeconstruction?_eq_some htd
      simp only []
      have hkeys : ∀ k < Sig.funArity g, k ≠ i →
          GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ t.persistent := by
        intro k hk hki
        have := deconstruction_mem_premise hrule hk
        rw [ite_eq_right hki, hth] at this
        exact ha.2.1 _ (hst.persistent_premise this rfl) rfl
      have hKDs : GFact.KD (registry.theory.normTerm (st.valuation ⟨i⟩)) ∈ s.persistent := by
        have := deconstruction_mem_premise hrule hi
        rw [ite_eq_left rfl, hth] at this
        exact hst.persistent_premise this rfl
      by_cases hkdc : (kdConcludedIn acc (registry.theory.normTerm (st.valuation ⟨i⟩)) &&
          !kdByUnfollowed hr.deduction.notFollows g i acc
            (registry.theory.normTerm (st.valuation ⟨i⟩)) &&
          !(fresh && cl.forbidden st)) = true
      · -- the run has its `KD` premise, which no step it may not follow concluded, and the
        -- theory does not forbid the step: the step itself
        rw [ite_eq_left hkdc]
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hkdc
        obtain ⟨hkdc, hforb⟩ := hkdc
        refine keepSt (fun a ha' p hp hra hrb hKDa => ?_) hfr (fun u hu => ?_) hkdFirst
          (fun _ => hforb)
        · obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi (hrule.symm.trans hrb)
          rw [hth] at hKDa
          exact absurd (kdByUnfollowed_iff.mpr ⟨rfl, p, hp, rfl, a, ha', hra, hKDa⟩)
            (by simp [hkdc.2])
        obtain ⟨k, -, hf⟩ := deconstruction_premise_cases hrule hu
        split at hf
        · rename_i hki
          subst hki
          rw [GFact.KD.injEq] at hf
          rw [hf, hth]
          exact (kd_mem_iff hacc).mpr hkdc.1
        · cases hf
      · -- the run has it only as `KU`, or a step of the run it may not follow concluded it: the
        -- theory's block
        rw [ite_eq_right hkdc]
        -- where the theory's blocks have no such step at the pair's symbol, the run has it only as
        -- `KU`: such a step of the run is one of the trace, before the step
        have hpremise : (GFact.KU (registry.theory.normTerm (st.valuation ⟨i⟩)) ∈ t.persistent ∧
            GFact.KD (registry.theory.normTerm (st.valuation ⟨i⟩)) ∉ t.persistent) ∨
            ((∃ p ∈ hr.deduction.notFollows, p.2 = g ∧ cl.unfollowed p.1 = true) ∧
              Known t (registry.theory.normTerm (st.valuation ⟨i⟩))) ∨
            (fresh = true ∧ cl.forbidden st = true ∧
              GFact.KD (registry.theory.normTerm (st.valuation ⟨i⟩)) ∈ t.persistent) := by
          by_cases hKD : GFact.KD (registry.theory.normTerm (st.valuation ⟨i⟩)) ∈ t.persistent
          · by_cases hfb : (fresh && cl.forbidden st) = true
            · rw [Bool.and_eq_true] at hfb
              exact .inr (.inr ⟨hfb.1, hfb.2, hKD⟩)
            have hby : kdByUnfollowed hr.deduction.notFollows g i acc
                (registry.theory.normTerm (st.valuation ⟨i⟩)) = true := by
              have := (kd_mem_iff hacc).mp hKD
              simp only [Bool.not_eq_true] at hfb
              simpa [this, hfb] using hkdc
            obtain ⟨rfl, p, hp, hpg, a, ha', hra, hKDa⟩ := kdByUnfollowed_iff.mp hby
            refine .inr (.inl ⟨⟨p, hp, hpg, ?_⟩, .inr hKD⟩)
            rcases hfrom a ha' p hp hra with hapre | hs
            · rw [← hth] at hKDa
              exact absurd hKDa (hpreFollows a hapre st (List.mem_singleton_self _) p hp hra
                (by rw [hpg]; exact hrule))
            · exact hs
          · exact .inl ⟨(ha.2.2 _ hKDs).resolve_left hKD, hKD⟩
        have hconc : ∀ f ∈ st.conclusion, f = GFact.KD (registry.theory.normTerm
            (.func g (constructionArgs st.valuation g))) := by
          intro f hf
          rwa [deconstruction_mem_conclusion hrule, hth] at hf
        have hnk := hkdNew _ (by rw [deconstruction_mem_conclusion hrule, hth])
        obtain ⟨t', gr, hKU'⟩ := cl.spec hF hacc hk honce hth hg hi hrule hstgood.2 hkeys hpremise
          hnk
        refine ⟨t', gr.run, ha.of_conclusions hst gr.le fun f hf =>
          .inr ⟨_, hconc f hf, .inr hKU'⟩, gr.kept, ?_,
          fun a ha' p hp hra => .inr (gr.noUnfollowed a ha' p hp hra)⟩
        rw [GDetailedTrace.kuFreeLabels_eq_nil_of_ku gr.silent,
          GDetailedTrace.kuFreeLabels_singleton_eq_nil (by simp [deconstruction_label hrule])]
  | none =>
      simp only []
      -- no deconstruction at a theory symbol, so it follows every step
      have hns := hfollowsNot fun p hp hrg => by
        have := theoryDeconstruction?_isSome (hsg p hp).2.1 (hsg p hp).2.2 hrg
        rw [htd] at this
        cases this
      cases hd : destruction? st.lawfulRule.rule with
      | some cρ =>
          -- a destruction
          obtain ⟨c, keys, ρ⟩ := cρ
          obtain ⟨hact, -, hconcl, hcmem, -, hkeysP⟩ := destruction?_spec hd
          have hcprem : GFact.KD (registry.theory.normTerm (c.eval st.valuation)) ∈ st.premise :=
            GStep.mem_premise.mpr ⟨_, hcmem, by rw [hth, evalT_KD]⟩
          simp only []
          by_cases hk' : kdConcludedIn acc (registry.theory.normTerm (c.eval st.valuation)) = true
          · -- the run has its carrier as `KD`: the step itself
            rw [ite_eq_left hk']
            refine keepSt hns hfr (fun u hu => ?_) hkdFirst (fun h => absurd h (notUnfollowed htd))
            rw [← hth, (GStep.kd_of_destruction hd u).1.mp hu] at hk'
            exact (kd_mem_iff hacc).mpr hk'
          · -- the run has its carrier only as `KU`: the walk down it
            rw [ite_eq_right hk']
            have hKDn : GFact.KD (registry.theory.normTerm (c.eval st.valuation)) ∉
                t.persistent := fun h => hk' ((kd_mem_iff hacc).mp h)
            have hKU := (ha.2.2 _ (hst.persistent_premise hcprem rfl)).resolve_left hKDn
            have hkeysKU : ∀ k ∈ keys,
                GFact.KU (registry.theory.normTerm (k.eval st.valuation)) ∈ t.persistent := by
              intro k hk''
              refine ha.2.1 _ (hst.persistent_premise ?_ rfl) rfl
              exact GStep.mem_premise.mpr ⟨_, hkeysP k hk'', by rw [hth, evalT_KU]⟩
            have hconc : ∀ f ∈ st.conclusion,
                f = GFact.KD (registry.theory.normTerm (ρ.eval st.valuation)) := by
              intro f hf
              rwa [DeconstructionFirst.mem_conclusion_of_eq hconcl, hth, evalT_KD] at hf
            have hconcMem : GFact.KD (registry.theory.normTerm (ρ.eval st.valuation)) ∈
                st.conclusion := by
              rw [DeconstructionFirst.mem_conclusion_of_eq hconcl, hth, evalT_KD]
            have hlab : ∀ a ∈ st.label, a.isKU = true := by
              intro a ha'; rw [GStep.label, hact] at ha'; simp at ha'
            rcases hr.reader hmem (readsKD_of_mem hcprem) (by simp [hnu]) with
              hco | ⟨c', keys', ρ', hd', hwalk⟩
            · rw [hco] at hd; simp [destruction?, AttackerRules.coerce] at hd
            · rw [hd] at hd'
              obtain ⟨rfl, rfl, rfl⟩ : c = c' ∧ keys = keys' ∧ ρ = ρ' := by simpa using hd'
              rcases hwalk with rfl | hdec | hwalk
              · -- it concludes its own premise, which the run has as `KU`: the conclusion would be
                -- known
                exact absurd (.inl hKU) (hkdNew _ hconcMem)
              · rw [htd] at hdec; cases hdec
              · obtain ⟨hnone, hsome⟩ := NormalDeduction.rebaseOnto_spec_with hr hacc hk.deduction
                  (fun u => GFact.KU u ∈ t.persistent) (fun _ h => h) walkFuel c keys hwalk hKU
                  hKDn hkeysKU
                cases hw : rebaseOnto registry acc st.valuation ρ walkFuel c keys with
                | none =>
                    -- the conclusion's term would be known
                    exact absurd (.inl (hnone hw)) (hkdNew _ hconcMem)
                | some lr =>
                    -- a destruction rule further down concludes it
                    obtain ⟨hlm, hla, hlsc, hlc, hlnone, hlprem⟩ := hsome lr hw
                    simp only []
                    have hprem' : ∀ f ∈ ({ st with lawfulRule := lr } : GStep Sig).premise,
                        (∃ u, f = GFact.KD u ∧ GFact.KD u ∈ t.persistent) ∨
                          ∃ u, f = GFact.KU u ∧ GFact.KU u ∈ t.persistent := by
                      intro f hf
                      obtain ⟨P, hP, rfl⟩ := GStep.mem_premise.mp hf
                      rcases hlprem P hP with ⟨q, rfl, hq⟩ | ⟨k, rfl, hk''⟩
                      · refine .inl ⟨_, ?_, hq⟩
                        show (GFactPattern.KD q).evalT st.theory st.valuation = _
                        rw [hth, evalT_KD]
                      · refine .inr ⟨_, ?_, hk''⟩
                        show (GFactPattern.KU k).evalT st.theory st.valuation = _
                        rw [hth, evalT_KU]
                    obtain ⟨t₂, htr₂, hle₂, hc₂⟩ := fire_available registry
                      (st := { st with lawfulRule := lr }) hlm hth hlsc
                      (by
                        apply Multiset.filter_eq_nil.mpr
                        intro f hf
                        rcases hprem' f hf with ⟨u, rfl, -⟩ | ⟨u, rfl, -⟩ <;> simp)
                      (by
                        intro f hf
                        rcases hprem' f hf with ⟨u, rfl, h⟩ | ⟨u, rfl, h⟩ <;> exact h)
                    have hconc' : ({ st with lawfulRule := lr } : GStep Sig).conclusion =
                        st.conclusion := by
                      simp only [GStep.conclusion, hlc, hconcl]
                    have hout' : OutsideTheory hr.deduction
                        ({ st with lawfulRule := lr } : GStep Sig) := by
                      refine ⟨fun g _ hrule => ?_, fun g i hg hi hrule => ?_⟩
                      · have := congrArg GProtocolRule.conclusions hrule
                        change lr.rule.conclusions = _ at this
                        simp [hlc, AttackerRules.kuApplyRule] at this
                      · have := theoryDeconstruction?_isSome hg hi hrule
                        change (theoryDeconstruction? hr.deduction.inT lr.rule).isSome = true
                          at this
                        rw [Option.isNone_iff_eq_none.mp hlnone] at this
                        cases this
                    have hnc : NoTransparentCoerce registry heads
                        ({ st with lawfulRule := lr } : GStep Sig) := by
                      intro hco
                      have := congrArg (·.rule.conclusions) hco
                      change lr.rule.conclusions = _ at this
                      simp [hlc, AttackerRules.coerce] at this
                    have hfa : CommutativeDeconstruction.FirstArgument
                        registry.theory.commutative ({ st with lawfulRule := lr } : GStep Sig) := by
                      intro f hf hrule
                      exact hout'.2 f 1 (hcomm f hf) (by rw [hcd.arity hf]; omega) hrule
                    have hlab' : ∀ a ∈ ({ st with lawfulRule := lr } : GStep Sig).label,
                        a.isKU = true := by
                      intro a ha'
                      obtain ⟨A, hA, -⟩ := GStep.mem_label.mp ha'
                      have hA' : A ∈ lr.rule.actions := hA
                      rw [hla] at hA'
                      cases hA'
                    have hKDρ : GFact.KD (registry.theory.normTerm (ρ.eval st.valuation)) ∈
                        t₂.persistent :=
                      hc₂ _ (hconc' ▸ hconcMem) rfl
                    refine ⟨t₂, GSteps.single htr₂, ha.of_conclusions hst hle₂ fun f hf =>
                      .inr ⟨_, hconc f hf, .inl hKDρ⟩,
                      hk.snoc_outside hsg hout' hnc hfa (fun u hu => hkdFirst u (hconc' ▸ hu))
                        (fun hf u hu => hfr hf u (hconc' ▸ hu)), ?_,
                      fun a ha' p hp hra => ?_⟩
                    · rw [GDetailedTrace.kuFreeLabels_singleton_eq_nil hlab',
                        GDetailedTrace.kuFreeLabels_singleton_eq_nil hlab]
                    · rw [List.mem_singleton.mp ha'] at hra
                      exact absurd ⟨p, hp, hra⟩ (hout'.not_unfollowed hsg)
      | none =>
          -- any other step: the step itself; a `KD` it reads is a `coerce`'s, which the run has
          refine keepSt hns hfr (fun u hu => ?_) hkdFirst (fun h => absurd h (notUnfollowed htd))
          rcases hr.reader hmem (readsKD_of_mem hu) (by simp [hnu]) with
            hco | ⟨c, keys, ρ, hd', -⟩
          · rw [coerce_mem_premise_iff hco, GFact.KD.injEq] at hu
            subst hu
            rcases ha.2.2 _ (hst.persistent_premise (coerce_mem_premise hco) rfl) with h | h
            · exact h
            · exact absurd h (hkuNew _ (by rw [coerce_mem_conclusion hco]))
          · rw [hd] at hd'; cases hd'

end Answer

/-! ## What a theory supplies for the product split -/

/-- What `SplitClosure.spec` states of the block `block`. -/
abbrev SplitClosure.Spec (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : TheoryDeduction Sig)
    (heads : List (TransparentHead registry)) (groups : List (SymbolGroup Sig.toGTermSignature))
    (block : GDetailedTrace Sig → Sig.GTerm → GDetailedTrace Sig) : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {v : Sig.GTerm},
    FreshFacts registry D → GSteps registry initialState acc t →
    Kept registry D heads true acc → GroupSplit.criterion groups acc →
    registry.theory.normTerm v = v → GFact.KD v ∈ t.persistent →
    (∃ G ∈ groups, G.headedT v = true) →
    ∃ t', Grows registry D heads true acc t (block acc v) t' ∧ GFact.KU v ∈ t'.persistent ∧
      GroupSplit.criterion groups (acc ++ block acc v) ∧
      ∀ x, GFact.KU x ∈ t'.persistent →
        GFact.KU x ∈ t.persistent ∨ GFact.KD x ∈ t'.persistent ∨ x.freshFree = true

/-- **What a theory supplies for the product split**, for its theory deduction `D` and the
transparent heads `heads`: its groups, each with what the split needs of it (`GroupSplit.Group`),
and the block that makes `KU v` known after a run that has `KD v`, for a normal form `v` headed by
one of them.  After a run that keeps what deconstruction before construction with fresh names
keeps and meets the split, the block extends the run (`Grows`) to one that has `KU v`, still meets
the split, and has `KU` of a term only where the run had it before, has its `KD`, or the term has
no fresh name. -/
structure SplitClosure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : TheoryDeduction Sig)
    (heads : List (TransparentHead registry)) : Type where
  /-- The groups whose products and inverses the split reads. -/
  groups : List (SymbolGroup Sig.toGTermSignature)
  /-- What the split needs of each group. -/
  group : ∀ G ∈ groups, GroupSplit.Group registry D G
  /-- A block exists, with `Spec`. -/
  exists_block : ∃ block : GDetailedTrace Sig → Sig.GTerm → GDetailedTrace Sig,
    SplitClosure.Spec registry D heads groups block

/-- The block, from the run so far and the term, chosen (`exists_block`). -/
noncomputable def SplitClosure.block {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : TheoryDeduction Sig}
    {heads : List (TransparentHead registry)}
    (c : SplitClosure registry D heads) :
    GDetailedTrace Sig → Sig.GTerm → GDetailedTrace Sig :=
  Classical.choose c.exists_block

/-- What `SplitClosure.block` does. -/
theorem SplitClosure.spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : TheoryDeduction Sig}
    {heads : List (TransparentHead registry)}
    (c : SplitClosure registry D heads) :
    SplitClosure.Spec registry D heads c.groups c.block :=
  Classical.choose_spec c.exists_block

/-- **No group**: the split reads nothing, and holds of every trace. -/
@[expose] def SplitClosure.empty {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : TheoryDeduction Sig}
    {heads : List (TransparentHead registry)} : SplitClosure registry D heads where
  groups := []
  group _ h := absurd h List.not_mem_nil
  exists_block := ⟨fun _ _ => [], fun _ _ _ _ _ _ h => by
    obtain ⟨_, hG, _⟩ := h
    cases hG⟩

/-- A group of the split has its operation among the theory's symbols. -/
theorem SplitClosure.op_inT {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : TheoryDeduction Sig}
    {heads : List (TransparentHead registry)} (S : SplitClosure registry D heads)
    {G : SymbolGroup Sig.toGTermSignature} (hG : G ∈ S.groups) : D.inT G.op = true :=
  (S.group G hG).op.2

/-- **Without theory symbols there is no group**, and the split holds of every trace. -/
theorem SplitClosure.groups_nil {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : TheoryDeduction Sig}
    {heads : List (TransparentHead registry)} (S : SplitClosure registry D heads)
    (hT : ∀ g, D.inT g = false) : S.groups = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun G hG => by
    have := S.op_inT hG
    rw [hT] at this
    cases this

/-! ## The elimination -/

/-- **What deconstruction before construction with normal deduction needs of a registry**, for
the transparent heads `heads`:

* normal deduction's requirements (`deduction`), whose registry is split, so that a rule
  concluding `KU` concludes it alone and logs it, and one concluding `KD` logs nothing;
* those of deconstruction at the first argument of a commutative symbol (`commutative`), whose
  symbols are the theory's (`commutativeTheory`, decided by the kernel);
* no union symbol in normal deduction's requirements (`noUnions`): the first pass does not
  answer the deconstruction of a union;
* the theory's block for a deconstruction whose `KD` premise the run has only as `KU`
  (`closure`);
* where the theory has one, its table of heads with the chain law on the traces that meet
  normal deduction (`chains`), which gives the criteria the impossible-chain closer
  (`ChainHeads.pattern`); none by default, and then the closer declines;
* what the theory supplies for the product split (`split`, `SplitClosure`): its groups and the
  block that makes a product known after its atoms; none for a theory without a group. -/
structure Requirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) :
    Type where
  deduction : NormalDeduction.Requirements registry
  commutative : CommutativeDeconstruction.Requirements registry
  commutativeTheory : registry.theory.commutative.all deduction.deduction.inT = true
  noUnions : deduction.unions = [] := by rfl
  closure : OrderClosure registry deduction.deduction heads
  chains : Option (ChainHeads registry (normalDeduction deduction.deduction)) := none
  /-- What the theory supplies for the product split; nothing for a theory without a group. -/
  split : SplitClosure registry deduction.deduction heads := .empty

namespace Requirements

variable (R : Requirements registry heads)

/-- **The requirements with the theory's table of heads and its chain law** (`chains`), which
the frontend adds where the kernel confirms them. -/
@[expose] def withChains (c : ChainHeads registry (normalDeduction R.deduction.deduction)) :
    Requirements registry heads :=
  { R with chains := some c }

/-- **The first pass**: no step concludes `KD t` after a step concluding `KU t`, and, with
`fresh`, no step concludes `KD` of a term without a fresh name. -/
@[expose] noncomputable def simulateAt (fresh : Bool) (dt : GDetailedTrace Sig) :
    GDetailedTrace Sig :=
  simulateWith registry fresh R.deduction.deduction.inT R.deduction.deduction.notFollows
    R.closure.forbidden R.closure.block dt

/-- The first pass without fresh names. -/
noncomputable abbrev simulate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  R.simulateAt false dt

/-- **The redundancy elimination of deconstruction before construction with normal
deduction**, with fresh names when `fresh`: the first pass, then the second
(`DeconstructionFirst.coerceKnown`), which turns a construction of a term deconstructed before
into a `coerce`, unless the term is an application of a transparent head. -/
@[expose] noncomputable def eliminateAt (fresh : Bool) (dt : GDetailedTrace Sig) :
    GDetailedTrace Sig :=
  DeconstructionFirst.coerceKnown (transparentTerm registry heads) (R.simulateAt fresh dt)

/-- The elimination without fresh names. -/
noncomputable abbrev eliminate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  R.eliminateAt false dt

theorem commutative_inT : ∀ f ∈ registry.theory.commutative, R.deduction.deduction.inT f = true :=
  fun f hf => List.all_eq_true.mp R.commutativeTheory f hf

include R in
theorem kuShape : KUShape registry :=
  let ⟨_, _, _, _, hs⟩ := R.deduction.split
  kuShape_of_split hs

include R in
theorem kdSilent : ∀ lr ∈ registry.rules, concludesKD lr.rule = true → lr.rule.actions = [] :=
  let ⟨_, _, _, _, hs⟩ := R.deduction.split
  kdSilent_of_split hs

variable {fresh : Bool} (hF : fresh = true → FreshFacts registry R.deduction.deduction)
include hF

/-- **The simulation.**  On a trace that meets normal deduction, pairing and the commutative
criterion, the first pass is a run from the initial state, to a state that answers the
original's; it keeps what the run keeps, derives no knowledge twice, has the original's labels
apart from `KU` actions, and its steps that some step may not follow are the trace's, or are at a
symbol where the theory's blocks have such steps; with `fresh`, it has no step the theory
forbids. -/
theorem simulate_spec {dt : GDetailedTrace Sig} {s : GState Sig}
    (h : GSteps registry initialState dt s) (hnd : normalDeduction R.deduction.deduction dt)
    (hp : pairingCriterion registry heads dt) (hc : CommutativeDeconstruction.criterion registry dt) :
    ∃ t, GSteps registry initialState (R.simulateAt fresh dt) t ∧ AnswersKU s t ∧
      Kept registry R.deduction.deduction heads fresh (R.simulateAt fresh dt) ∧
      DerivedOnce (R.simulateAt fresh dt) ∧
      (R.simulateAt fresh dt).kuFreeLabels = dt.kuFreeLabels ∧
      (∀ a ∈ R.simulateAt fresh dt, ∀ p ∈ R.deduction.deduction.notFollows,
        a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 →
          a ∈ dt ∨ R.closure.unfollowed p.1 = true) ∧
      ∀ a ∈ R.simulateAt fresh dt, (fresh && R.closure.forbidden a) = false := by
  induction h with
  | refl =>
      exact ⟨initialState, .refl _, AnswersKU.refl _, Kept.nil, derivedOnce_nil, rfl,
        fun a ha => absurd ha List.not_mem_nil, fun a ha => absurd ha List.not_mem_nil⟩
  | @ext _ _ dt st hpre hlast ih =>
      have hsub := List.sublist_append_left dt [st]
      obtain ⟨t, hacc, ha, hk, honce, hlab, hfrom, hforb⟩ :=
        ih (hnd.sublist hsub) (StepLocal.sublist hp hsub) (StepLocal.sublist hc hsub)
      obtain ⟨t', hrun, ha', hk', hlab', hunf'⟩ := answer_spec R.deduction R.commutative
        R.commutative_inT R.closure hF R.noUnions hpre hacc hk honce hfrom hnd (hp st (by simp))
        (hc st (by simp)) hlast ha
      obtain ⟨u, hu, hle⟩ := appendNew_runs hacc hrun
      unfold simulateAt at *
      rw [simulateWith_snoc]
      refine ⟨u, hu, ha'.mono hle, hk'.sublist (appendNew_sublist _ _), honce.appendNew _, ?_,
        fun a ha'' p hp hra => ?_, fun a ha'' => ?_⟩
      · rw [kuFreeLabels_appendNew, hlab, hlab', GDetailedTrace.kuFreeLabels_append]
      · rcases List.mem_append.mp ((appendNew_sublist _ _).subset ha'') with h | h
        · exact (hfrom a h p hp hra).imp_left (List.mem_append_left _)
        · exact (hunf' a h p hp hra).imp_left fun h' => by
            rw [h'.1]
            exact List.mem_append_right _ (List.mem_singleton_self _)
      · rcases List.mem_append.mp ((appendNew_sublist _ _).subset ha'') with h | h
        · exact hforb a h
        · -- a forbidden step is one that some step may not follow, which the answer has only as
          -- the step itself, when not forbidden, or from a block that may have one
          cases hfa : (fresh && R.closure.forbidden a) with
          | false => rfl
          | true =>
              rw [Bool.and_eq_true] at hfa
              obtain ⟨p, hp, hra, hns⟩ := R.closure.forbidden_unfollowed a hfa.2
              rcases hunf' a h p hp hra with ⟨rfl, hst⟩ | hs
              · rw [hfa.1, hfa.2] at hst; cases hst
              · rw [hns] at hs; cases hs

variable {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
  (hnd : normalDeduction R.deduction.deduction dt) (hp : pairingCriterion registry heads dt)
  (hc : CommutativeDeconstruction.criterion registry dt)
include htr hnd hp hc

theorem simulate_traces : registry.DetailedTraces (R.simulateAt fresh dt) :=
  let ⟨_, hs⟩ := htr
  let ⟨t, ht, _⟩ := R.simulate_spec hF hs hnd hp hc
  ⟨t, ht⟩

theorem simulate_kept : Kept registry R.deduction.deduction heads fresh (R.simulateAt fresh dt) ∧
    DerivedOnce (R.simulateAt fresh dt) :=
  let ⟨_, hs⟩ := htr
  let ⟨_, _, _, hk, ho, _⟩ := R.simulate_spec hF hs hnd hp hc
  ⟨hk, ho⟩

private theorem steps_mem : ∀ st ∈ R.simulateAt fresh dt, st.lawfulRule ∈ registry.rules :=
  fun _ hst => registry.rule_mem_of_mem (R.simulate_traces hF htr hnd hp hc) hst

/-- The second pass keeps the conclusions and labels of the first pass, in order. -/
theorem eliminate_map : (R.eliminateAt fresh dt).map (fun st => (st.conclusion, st.label)) =
    (R.simulateAt fresh dt).map fun st => (st.conclusion, st.label) :=
  DeconstructionFirst.coerceKnown_map R.kuShape (R.steps_mem hF htr hnd hp hc)

/-- **The elimination keeps the labels** that are no `KU` actions, in order. -/
theorem kuFreeLabels_eliminate : (R.eliminateAt fresh dt).kuFreeLabels = dt.kuFreeLabels := by
  have := congrArg (List.map Prod.snd) (R.eliminate_map hF htr hnd hp hc)
  simp only [List.map_map, Function.comp_def] at this
  rw [DeconstructionFirst.kuFreeLabels_of_labels this]
  let ⟨_, hs⟩ := htr
  exact (R.simulate_spec hF hs hnd hp hc).choose_spec.2.2.2.2.1

/-- The elimination keeps a trace a trace of the registry. -/
theorem eliminate_traces : registry.DetailedTraces (R.eliminateAt fresh dt) :=
  DeconstructionFirst.coerceKnown_traces R.deduction.normal.coerce_mem
    (R.simulate_traces hF htr hnd hp hc)

/-- **The elimination's result meets the criterion** of deconstruction before construction: it
puts the `coerce` at every term that is not transparent, which is more than the criterion asks
at the carrier's gate (`DeconstructionFirst.of_coerced`). -/
theorem eliminate_criterion :
    DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise
      (R.eliminateAt fresh dt) := by
  have hmap := congrArg (List.map Prod.fst) (R.eliminate_map hF htr hnd hp hc)
  simp only [List.map_map, Function.comp_def] at hmap
  have ha := DeconstructionFirst.PairwiseOrdered.of_map_conclusion
    (R := fun A B => ∀ t, GFact.KU t ∈ A → GFact.KD t ∉ B) hmap
    (R.simulate_kept hF htr hnd hp hc).1.first
  have hb := DeconstructionFirst.coerceKnown_kuAfterKD R.kuShape
    (transparent := transparentTerm registry heads) (R.steps_mem hF htr hnd hp hc)
  exact DeconstructionFirst.of_coerced _ (List.Pairwise.and ha hb)

/-- **With `fresh`, the elimination's result meets the fresh-names criterion**: the first pass
keeps it, and the second keeps the conclusions. -/
theorem eliminate_freshNames (hf : fresh = true) : freshNamesCriterion (R.eliminateAt fresh dt) :=
  freshNamesCriterion_conclusionOnly _ _ (R.eliminate_map hF htr hnd hp hc).symm
    ((R.simulate_kept hF htr hnd hp hc).1.freshNames hf)

omit hF htr hnd hp hc in
/-- A step of the second pass's result is a step of the first pass's, or a `coerce` of a term
that is no application of a transparent head. -/
theorem mem_eliminate {b : GStep Sig} (hb : b ∈ R.eliminateAt fresh dt) :
    b ∈ R.simulateAt fresh dt ∨ (b.lawfulRule = AttackerRules.coerce Sig ∧
      ∀ t, GFact.KU t ∈ b.conclusion → transparentTerm registry heads t = false) := by
  obtain ⟨pre, st₁, hpf, hm⟩ := GDetailedTrace.mem_rewrite hb
  rw [List.mem_singleton] at hm
  subst hm
  have hst₁ : st₁ ∈ R.simulateAt fresh dt := hpf.subset (by simp)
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

/-- **With `fresh`, the elimination's result has no step the theory forbids**: the first pass
has none, and the second adds only `coerce`s, which are no deconstructions. -/
theorem eliminate_noForbidden (hf : fresh = true) :
    ∀ b ∈ R.eliminateAt fresh dt, R.closure.forbidden b = false := by
  intro b hb
  let ⟨_, hs⟩ := htr
  have hsim := (R.simulate_spec hF hs hnd hp hc).choose_spec.2.2.2.2.2.2
  rcases R.mem_eliminate hb with h | ⟨hco, -⟩
  · simpa [hf] using hsim b h
  · cases hfb : R.closure.forbidden b with
    | false => rfl
    | true =>
        obtain ⟨p, -, hrg⟩ := R.closure.unfollowed_of_forbidden hfb
        rw [hco] at hrg
        exact absurd hrg coerce_ne_kdTheoryRule

/-- **The elimination's result meets the criteria before it**: normal deduction, pairing,
deconstruction at the first argument of a commutative symbol, and the merges. -/
theorem eliminate_kept :
    normalDeduction R.deduction.deduction (R.eliminateAt fresh dt) ∧
      pairingCriterion registry heads (R.eliminateAt fresh dt) ∧
      CommutativeDeconstruction.criterion registry (R.eliminateAt fresh dt) ∧
      MergedBy GFact.isKU (R.eliminateAt fresh dt) ∧
      MergedBy GFact.isKD (R.eliminateAt fresh dt) := by
  obtain ⟨hk, ho⟩ := R.simulate_kept hF htr hnd hp hc
  have hsg : NotFollowsOk R.deduction.deduction := R.deduction.notFollows_spec
  have hout : ∀ b, b.lawfulRule = AttackerRules.coerce Sig → OutsideTheory R.deduction.deduction b :=
    fun b hb => outsideTheory_of_coerce hb
  have hsub : List.Sublist ((R.eliminateAt fresh dt).map fun st => (st.conclusion, st.label))
      ((R.simulateAt fresh dt).map fun st => (st.conclusion, st.label)) := by
    rw [R.eliminate_map hF htr hnd hp hc]
  refine ⟨⟨fun b hb => ?_, ?_⟩, fun b hb => ?_, fun b hb => ?_,
    MergedBy.of_map_sublist hsub ho.1, MergedBy.of_map_sublist hsub ho.2⟩
  · rcases R.mem_eliminate hb with h | ⟨h, -⟩
    · exact hk.deduction.1 b h
    · exact (hout b h).normal
  · unfold Requirements.eliminateAt DeconstructionFirst.coerceKnown
    refine PairwiseOrdered.rewrite hk.deduction.2 fun pre st _ => ?_
    unfold DeconstructionFirst.coerceKnownStep
    split
    · split
      · exact .inr fun x hx y => by
          rw [List.mem_singleton.mp hx]
          exact (outsideTheory_of_coerce rfl).follows hsg y
      · exact .inl rfl
    · exact .inl rfl
  · rcases R.mem_eliminate hb with h | ⟨-, hnt⟩
    · exact hk.pairing b h
    · intro _ h hh args hlen hku
      have := hnt _ hku
      rw [transparentTerm, headFor_isSome registry heads hh hlen] at this
      cases this
  · rcases R.mem_eliminate hb with h | ⟨h, -⟩
    · exact hk.commutative b h
    · intro f _ hr'
      rw [h] at hr'
      exact coerce_ne_kdTheoryRule hr'

end Requirements

/-! ## The criterion among a model's criteria -/

/-- Without fresh names, the elimination needs nothing more. -/
theorem noFreshFacts {D : TheoryDeduction Sig} : false = true → FreshFacts registry D := nofun

/-- **Deconstruction before construction with normal deduction, as a redundancy criterion** on
top of the built-in criteria with normal deduction (`Builtin.deductionCriteria`): its
elimination's result meets them, and the criterion. -/
def step {heads : List (TransparentHead registry)} (R : Requirements registry heads) :
    RedundancyStep registry
      (Builtin.deductionCriteria registry heads R.deduction R.commutative).NonRedundant where
  criterion := DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise
  eliminate := RedundancyStep.Pass.exists
    { eliminate := R.eliminate
      valid dt hv h :=
        have h' := Builtin.nonRedundant_iff_deduction.mp h
        hv.of_kuFreeLabels (R.eliminate_traces noFreshFacts hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2)
          (R.kuFreeLabels_eliminate noFreshFacts hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2)
      establishes dt hv h :=
        have h' := Builtin.nonRedundant_iff_deduction.mp h
        R.eliminate_criterion noFreshFacts hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2
      preserves dt hv h := by
        have h' := Builtin.nonRedundant_iff_deduction.mp h
        obtain ⟨hnd, hpair, hcomm, hku, hkd⟩ :=
          R.eliminate_kept noFreshFacts hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2
        exact Builtin.nonRedundant_iff_deduction.mpr ⟨R.deduction.normalConstruction_of_normalDeduction
          (R.eliminate_traces noFreshFacts hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2) hnd, hnd, hpair, hku, hkd, hcomm⟩
      labels dt hv h :=
        have h' := Builtin.nonRedundant_iff_deduction.mp h
        R.kuFreeLabels_eliminate noFreshFacts hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2 }

/-! ## With fresh names -/

/-- **What deconstruction before construction with fresh names needs of a registry with normal
deduction `D`, beyond deconstruction before construction**: what building a term without a fresh
name from public names needs of its rules and carrier (`FreshNames.Construction`: the check of
the rules the kernel decides, with variable origination through argument-wise positions, and the
carrier's construction laws), and the theory's law that an application of one of its symbols
that is its own normal form is a normal application (`canonical`), so that the construction of a
normal form meets normal deduction.  The part of fresh names' requirements about the rules that
read `KD` (`FreshNames.ruleOkB`) is not needed: normal deduction's (`readerOkB`) takes its
place. -/
structure FreshRequirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : TheoryDeduction Sig) : Type where
  construction : FreshNames.Construction registry
  canonical : ∀ (g : Sig.FunSym) (args : List Sig.GTerm), D.inT g = true →
    registry.theory.normTerm (.func g args) = .func g args → D.normalApp g args = true

/-- What building a term from public names needs, from the requirements. -/
theorem FreshRequirements.facts {D : TheoryDeduction Sig} (F : FreshRequirements registry D) :
    FreshFacts registry D :=
  ⟨F.construction.pub_mem, F.construction.kuApply_mem, F.construction.reachable, F.canonical,
    F.construction.laws⟩

/-- **The impossible-chain closer of the requirements' table of heads** (`Requirements.chains`),
as a pattern of the traces the built-in criteria with normal deduction keep, whatever the
criterion on top: the chain law holds on the traces that meet normal deduction.  None where the
theory has no table. -/
@[expose] def chainPatterns {heads : List (TransparentHead registry)}
    (R : Requirements registry heads) {C : GDetailedTrace Sig → Prop} :
    List (ForbiddenPattern registry fun dt =>
      (Builtin.deductionCriteria registry heads R.deduction R.commutative).NonRedundant dt ∧
        C dt) :=
  match R.chains with
  | some c => [c.pattern.weaken fun _ h => (Builtin.nonRedundant_iff_deduction.mp h.1).2.1]
  | none => []

/-- The elimination of `freshStep`, and its facts. -/
@[expose] noncomputable def freshPass {heads : List (TransparentHead registry)}
    (R : Requirements registry heads) (F : FreshRequirements registry R.deduction.deduction) :
    RedundancyStep.Pass registry
      (Builtin.deductionCriteria registry heads R.deduction R.commutative).NonRedundant
      fun dt => DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise dt ∧
        freshNamesCriterion dt where
  eliminate := R.eliminateAt true
  valid dt hv h :=
    have h' := Builtin.nonRedundant_iff_deduction.mp h
    hv.of_kuFreeLabels (R.eliminate_traces (fun _ => F.facts) hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2)
      (R.kuFreeLabels_eliminate (fun _ => F.facts) hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2)
  establishes dt hv h :=
    have h' := Builtin.nonRedundant_iff_deduction.mp h
    ⟨R.eliminate_criterion (fun _ => F.facts) hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2,
      R.eliminate_freshNames (fun _ => F.facts) hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2 rfl⟩
  preserves dt hv h := by
    have h' := Builtin.nonRedundant_iff_deduction.mp h
    obtain ⟨hnd, hpair, hcomm, hku, hkd⟩ :=
      R.eliminate_kept (fun _ => F.facts) hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2
    exact Builtin.nonRedundant_iff_deduction.mpr ⟨R.deduction.normalConstruction_of_normalDeduction
      (R.eliminate_traces (fun _ => F.facts) hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2) hnd, hnd, hpair,
      hku, hkd, hcomm⟩
  labels dt hv h :=
    have h' := Builtin.nonRedundant_iff_deduction.mp h
    R.kuFreeLabels_eliminate (fun _ => F.facts) hv.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2

/-- **Deconstruction before construction with fresh names, as one redundancy criterion** on top
of the built-in criteria with normal deduction: no step concludes `KD t` after a step concluding
`KU t`, a step concluding `KU t` after a step concluding `KD t` is a `coerce` unless `t` is
transparent or an application of a symbol at which the carrier is not argument-wise, and no step
concludes `KD` of a term without a fresh name (Tamarin's forbidden-`KD` condition).  One elimination establishes both (`Requirements.eliminateAt true`), and the
criterion contributes the forbidden pattern `kdFresh`, and the impossible-chain closer where the
requirements have a table of heads (`chainPatterns`): Tamarin's `hasImpossibleChain` reads its
forbidden-`KD` condition too, for a chain from a term without fresh names. -/
@[expose] def freshStep {heads : List (TransparentHead registry)} (R : Requirements registry heads)
    (F : FreshRequirements registry R.deduction.deduction) :
    RedundancyStep registry
      (Builtin.deductionCriteria registry heads R.deduction R.commutative).NonRedundant where
  criterion dt :=
    DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise dt ∧ freshNamesCriterion dt
  eliminate := (freshPass R F).exists
  patterns := [(kdFresh F.construction.laws).weaken fun _ h => ⟨h.1, h.2.2⟩] ++ chainPatterns R

end DeductionOrder

/-- **The built-in redundancy criteria of a model whose theory has normal deduction, with
deconstruction before construction**: those with normal deduction (`Builtin.deductionCriteria`:
normal construction, normal deduction, pairing, the merges, deconstruction at the first argument
of a commutative symbol), then deconstruction before construction (Tamarin's N6), for a registry
that passes their requirements (`DeductionOrder.Requirements`). -/
def Builtin.deductionOrderCriteria (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (R : DeductionOrder.Requirements registry heads) :
    RedundancyCriteria registry :=
  (Builtin.deductionCriteria registry heads R.deduction R.commutative).extend (DeductionOrder.step R)

/-- The traces the built-in criteria with normal deduction and deconstruction before
construction keep: those of the criteria with normal deduction
(`Builtin.nonRedundant_iff_deduction`), on which no step concludes `KD t` after a step
concluding `KU t`, and a step concluding `KU t` after a step concluding `KD t` is a `coerce`
unless `t` is an application of a transparent head or of a symbol at which the carrier is not
argument-wise. -/
theorem Builtin.nonRedundant_iff_deductionOrder {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {dt : GDetailedTrace Sig} :
    (Builtin.deductionOrderCriteria registry heads R).NonRedundant dt ↔
      normalConstructionCriterion R.deduction.normal.inT dt ∧
        normalDeduction R.deduction.deduction dt ∧ pairingCriterion registry heads dt ∧
        MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise dt :=
  ⟨fun h => ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩,
    fun h => ⟨⟨⟨⟨⟨⟨⟨trivial, h.1⟩, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2.1⟩,
      h.2.2.2.2.2.2⟩⟩

/-- **The checker's evidence for the built-in criteria with normal deduction and deconstruction
before construction**, with `MergeFacts`: eager splitting of every transparent head
(`Reduction.kuImplicit`), the merges (`Reduction.kuUnique`, `Reduction.kdUnique`), the
ordering of a deconstruction before a construction of one term (`Reduction.kdBeforeKu`), as
Tamarin's simplifier orders them (`exploitUniqueMsgOrder`), and the normal-form condition on the
construction nodes of the symbols the theory names (`Reduction.constructionNormal`).  It is data; its certificate is
`Builtin.deductionOrderEvidence_sound`. -/
@[expose, instance_reducible]
def Builtin.deductionOrderEvidence (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (_hm : MergeFacts registry)
    (R : DeductionOrder.Requirements registry heads) :
    Refutation.Checker.ReductionEvidence (Builtin.deductionOrderCriteria registry heads R) where
  transparent := heads.map fun h => (h.f, h.arity)
  kuUnique := true
  kdUnique := true
  kdBeforeKu := true
  constructionNormal := R.deduction.irreducibleAt
  constructionNormalAC := R.deduction.irreducibleACAt

/-- **The certificate of `Builtin.deductionOrderEvidence`**: on the traces the criteria keep, a
construction at a symbol of the theory concludes no pair, so eager splitting is sound
(`transparentSplit_normal`); the merges hold; and a step concluding `KD u` comes before a step
logging `KU u`, which is a `coerce` unless `u` is an application of a transparent head or of a
symbol at which the carrier is not argument-wise (`DeconstructionFirst.kdBeforeKu_of_criterion`). -/
theorem Builtin.deductionOrderEvidence_sound (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (hm : MergeFacts registry)
    (R : DeductionOrder.Requirements registry heads) :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _
      (Builtin.deductionOrderCriteria registry heads R)
      (Builtin.deductionOrderEvidence registry heads hm R) := by
  refine @Refutation.Checker.ReductionEvidenceSound.mk Sig _ registry _ _
    (Builtin.deductionOrderEvidence registry heads hm R) (fun p hp => ?_)
    (fun _ _ hv hn _ _ hi hj _ hli hlj => kuLogged_unique hm.ku hv.1 hn.1.1.1.2 hi hj hli hlj)
    (fun _ _ hv hn _ _ hi hj _ hci hcj => kdConcluded_unique hm.kd hv.1 hn.1.1.2 hi hj hci hcj)
    (fun _ dt hv hn i j hi hj u hkd hku => ?_) (fun _ hu => nomatch hu) (fun _ hG => nomatch hG)
    (fun _ hg => R.deduction.constructionIrreducible
      (fun _ _ hn => (Builtin.nonRedundant_iff_deductionOrder.mp hn).2.1) hg)
    (fun _ hg => R.deduction.constructionIrreducibleAC
      (fun _ _ hn => (Builtin.nonRedundant_iff_deductionOrder.mp hn).2.1) hg)
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
    exact transparentSplit_normal R.deduction.normal (fun _ h => h.1.1.1.1.2)
      (fun _ h => h.1.1.1.1.1.1.2) hh
  · obtain ⟨hlt, hor⟩ := DeconstructionFirst.kdBeforeKu_of_criterion hm.ku R.kdSilent hv.1 hn.2
      hi hj hkd hku
    refine ⟨hlt, hor.imp_right (Or.imp (fun ht => ?_) fun ht => ?_)⟩
    · cases u with
      | metaVar e => exact e.elim
      | func f args =>
          simp only [transparentTerm, Option.isSome_iff_exists] at ht
          obtain ⟨h, hh⟩ := ht
          obtain ⟨hmem, hf, hlen⟩ := headFor_spec registry heads hh
          exact ⟨(h.f, h.arity), List.mem_map_of_mem hmem, args, hlen.symm, by rw [hf]⟩
      | fresh _ => simp [transparentTerm] at ht
      | const _ => simp [transparentTerm] at ht
    · cases u with
      | metaVar e => exact e.elim
      | func f args => exact ⟨f, args, rfl, by simpa [nonArgwiseHead] using ht⟩
      | fresh _ => simp [nonArgwiseHead] at ht
      | const _ => simp [nonArgwiseHead] at ht

/-! ## With fresh names -/

/-- **The built-in redundancy criteria of a model whose theory has normal deduction, with
deconstruction before construction and fresh names, below the product split**: those with normal deduction
(`Builtin.deductionCriteria`), then deconstruction before construction with fresh names as one
criterion (`DeductionOrder.freshStep`: Tamarin's N6 and its forbidden-`KD` condition), for a
registry that passes their requirements (`DeductionOrder.Requirements` and
`DeductionOrder.FreshRequirements`). -/
@[expose] def Builtin.freshOrderCriteria (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) :
    RedundancyCriteria registry :=
  (Builtin.deductionCriteria registry heads R.deduction R.commutative).extend
    (DeductionOrder.freshStep R F)

/-- The traces the built-in criteria with normal deduction, deconstruction before construction
and fresh names keep: those of the criteria with deconstruction before construction
(`Builtin.nonRedundant_iff_deductionOrder`) on which no step concludes `KD` of a term without a
fresh name. -/
theorem Builtin.nonRedundant_iff_freshOrder {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    {dt : GDetailedTrace Sig} :
    (Builtin.freshOrderCriteria registry heads R F).NonRedundant dt ↔
      normalConstructionCriterion R.deduction.normal.inT dt ∧
        normalDeduction R.deduction.deduction dt ∧ pairingCriterion registry heads dt ∧
        MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise dt ∧
          freshNamesCriterion dt :=
  ⟨fun h => ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2.1,
      h.2.2⟩,
    fun h => ⟨⟨⟨⟨⟨⟨⟨trivial, h.1⟩, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2.1⟩,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩⟩

/-- **The checker's evidence for the built-in criteria with normal deduction, deconstruction
before construction and fresh names**: that of the criteria with deconstruction before
construction (`Builtin.deductionOrderEvidence`), and that the criteria include fresh names, which
what builds or checks a concrete trace reads.  Its certificate is
`Builtin.freshOrderEvidence_sound`. -/
@[expose, instance_reducible]
def Builtin.freshOrderEvidence (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (hm : MergeFacts registry)
    (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) :
    Refutation.Checker.ReductionEvidence (Builtin.freshOrderCriteria registry heads R F) :=
  (Builtin.deductionOrderEvidence registry heads hm R).transfer _ true

/-- **The certificate of `Builtin.freshOrderEvidence`**, as that of
`Builtin.deductionOrderEvidence`: the criteria with fresh names keep fewer traces. -/
theorem Builtin.freshOrderEvidence_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (hm : MergeFacts registry)
    (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _
      (Builtin.freshOrderCriteria registry heads R F)
      (Builtin.freshOrderEvidence registry heads hm R F) :=
  (Builtin.deductionOrderEvidence_sound registry heads hm R).transfer
    (R' := Builtin.freshOrderCriteria registry heads R F) (fun _ h => ⟨h.1, h.2.1⟩) true

end Tamalean.Metatheory
