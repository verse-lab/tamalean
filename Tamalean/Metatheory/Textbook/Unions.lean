module

public import Tamalean.Metatheory.Textbook.Simulation
public import Tamalean.Metatheory.Normalized.UnionDeconstruction
import Tamalean.Metatheory.NonRedundant.TraceSurgery
import Tamalean.Metatheory.Normalized.FreshnessSound

/-!
# Taking a union apart, against the split attacker with destructor constructions

The textbook attacker of a model over a union takes a union he knows apart, `[K(x ++ y)] --> [K(x)]`
(a theory's rule).  The split attacker takes apart a union whose `KD` it has, `[KD(x ++
y)] --> [KD(x)]` (`AttackerRules.kdUnionRule`); a union it built itself, it built from parts it
knows.  So the simulation of the textbook attacker by the split attacker with destructor
constructions over unions (`TextbookAttacker.simulate_union`) keeps, besides the relation of the
runs (`TextbookAttacker.Rel`), where the split attacker with destructor constructions has each term
the textbook attacker knows from (`TextbookAttacker.Orig`): its `KD`, or its parts, that is the
arguments of an application of an argument-wise symbol and the elements of a union, which the
textbook attacker knows or which are elements of a union whose `KD` the split attacker with
destructor constructions has (`TextbookAttacker.Avail`).

* A received message has its `KD`; a public name and a fresh name have no parts.
* An application of a union symbol has the elements of its two parts, and one of an argument-wise
  symbol its arguments.  One of a theory symbol that does not cancel is no application of an
  argument-wise symbol (`GTheory.NoCancel`), and only a union symbol's is a union
  (`GTheory.UnionRoots`).
* An application of a destructor that reduces by an equation `d(…, g(…, y, …), …) = y` yields a
  direct argument of an argument-wise symbol `g`.  Where the textbook attacker built `g(…, y, …)`
  himself, he knows `y` already; otherwise the split attacker with destructor constructions has the
  `KD` of `g(…, y, …)`, and the equation's deconstruction rule (`AttackerRules.kdApplyRule`) gives
  him the `KD` of `y`.
* Taking `x` out of a union `w`: with the `KD` of `w`, the union deconstruction of the split
  attacker with destructor constructions gives the `KD` of `x`, and `coerce` its `KU`.  Otherwise he
  learns each element of `x`, which the textbook attacker knows or which he takes out of a union
  whose `KD` he has, and builds `x` by constructions at the union symbol.

The union symbols are those the theories' rules take apart (`ModuloTheory.unionSymbols`).  What a
model has to meet is `TextbookAttacker.UnionRequirements` (`Requirements.lean`), among it that the
split attacker has its union deconstruction at each of them.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
  Tamalean.Metatheory.DeconstructionFirst Tamalean.Engine.DeconstructionFirst
  Tamalean.Metatheory.DestructorConstructions

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace TextbookAttacker

/-! ## Blocks of the attacker -/

open Tamalean.Spec.TextbookAttacker

section Blocks

variable {R : GRuleRegistry Sig} [RegistryCarrier R]

/-- **A block of the attacker from `s` to `s'`**: steps that keep the linear facts and every
persistent fact, and log only `KU`. -/
def KUBlock (R : GRuleRegistry Sig) [RegistryCarrier R]
    (s : GState Sig) (blk : GDetailedTrace Sig) (s' : GState Sig) :
    Prop :=
  GSteps R s blk s' ∧ s'.linear = s.linear ∧ s.persistent ⊆ s'.persistent ∧
    ∀ st ∈ blk, ∀ a ∈ st.label, a.isKU = true

theorem KUBlock.refl (s : GState Sig) : KUBlock R s [] s :=
  ⟨.refl s, rfl, fun _ h => h, by simp⟩

theorem KUBlock.trans {s₁ s₂ s₃ : GState Sig} {b₁ b₂ : GDetailedTrace Sig}
    (h₁ : KUBlock R s₁ b₁ s₂) (h₂ : KUBlock R s₂ b₂ s₃) : KUBlock R s₁ (b₁ ++ b₂) s₃ :=
  ⟨h₁.1.append h₂.1, h₂.2.1.trans h₁.2.1, fun _ h => h₂.2.2.1 (h₁.2.2.1 h), by
    intro st hst
    rcases List.mem_append.mp hst with h | h
    · exact h₁.2.2.2 st h
    · exact h₂.2.2.2 st h⟩

/-- **A step that reads and concludes persistent facts only, and logs only `KU`, is a block.** -/
theorem KUBlock.fire {s : GState Sig} {st : GStep Sig} (hmem : st.lawfulRule ∈ R.rules)
    (hth : st.theory = R.theory) (hside : st.sideConditionsHold)
    (hprem : ∀ f ∈ st.premise, f.isPersistent = true ∧ f ∈ s.persistent)
    (hconc : ∀ f ∈ st.conclusion, f.isPersistent = true)
    (hku : ∀ a ∈ st.label, a.isKU = true) :
    KUBlock R s [st] ⟨s.linear, s.persistent ∪ filterPersistent st.conclusion⟩ := by
  refine ⟨GSteps.single (fire_persistent (registry := R) hmem hth hside
      (filterLinear_eq_zero fun f hf => (hprem f hf).1)
      (fun f hf => (hprem f (mem_filterPersistent.mp hf).1).2)
      (filterLinear_eq_zero hconc)), rfl, fun _ h => Finset.mem_union_left _ h, ?_⟩
  intro st' hst'
  rw [List.mem_singleton.mp hst']
  exact hku

theorem KUBlock.kuFreeLabels {s s' : GState Sig} {blk : GDetailedTrace Sig}
    (h : KUBlock R s blk s') : blk.kuFreeLabels = [] :=
  GDetailedTrace.kuFreeLabels_eq_nil_of_ku h.2.2.2

/-- A block keeps the relation of the runs. -/
theorem Rel.block {g : GFact Sig → GFact Sig} {sA sB sB' : GState Sig} {blk : GDetailedTrace Sig}
    (hrel : Rel g sA sB) (h : KUBlock R sB blk sB') : Rel g sA sB' :=
  ⟨h.2.1.trans hrel.1, fun f hf => h.2.2.1 (hrel.2 f hf)⟩

/-- **A step that reads and concludes only persistent facts keeps the relation**, when the other
run, after a block, has the images of its conclusions. -/
theorem Rel.persistent_step {g : GFact Sig → GFact Sig} {sA sA' sB sB' : GState Sig}
    {st : GStep Sig} (ht : GTransition R sA st sA') (hrel : Rel g sA sB)
    (hlin : sB'.linear = sB.linear) (hsub : sB.persistent ⊆ sB'.persistent)
    (hP : filterLinear st.premise = 0) (hQ : filterLinear st.conclusion = 0)
    (hconc : ∀ f ∈ st.conclusion, f.isPersistent = true → g f ∈ sB'.persistent) :
    Rel g sA' sB' := by
  cases ht with
  | mk _ frame _ _ _ _ =>
    obtain ⟨hl, hp⟩ := hrel
    refine ⟨?_, ?_⟩
    · simp only at hl ⊢
      rw [hlin, hl, hP, hQ]
    · intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact hsub (hp f hf)
      · obtain ⟨hfm, hfp⟩ := mem_filterPersistent.mp hf
        exact hconc f hfm hfp

theorem mem_fire_conclusion {s : GState Sig} {st : GStep Sig} {f : GFact Sig}
    (hf : f ∈ st.conclusion) (hp : f.isPersistent = true) :
    f ∈ (⟨s.linear, s.persistent ∪ filterPersistent st.conclusion⟩ : GState Sig).persistent :=
  Finset.mem_union_right _ (mem_filterPersistent.mpr ⟨hf, hp⟩)

end Blocks

/-! ## Where the split attacker with destructor constructions has a term from -/

section Origin

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]

/-- **An element the split attacker with destructor constructions can take out**, for the union
symbol `u`: the textbook attacker knows it, or it is an element of a union in normal form whose `KD`
the split attacker with destructor constructions has. -/
def Avail (sT sF : GState Sig) (u : Sig.FunSym) (e : Sig.GTerm) : Prop :=
  knowFact Sig e ∈ sT.persistent ∨
    ∃ w, GFact.KD w ∈ sF.persistent ∧ registry.theory.normTerm w = w ∧ e ∈ AC.bag u w

/-- **Where the split attacker with destructor constructions has a term from**: its `KD`, or its
parts: the textbook attacker knows the arguments of an application of an argument-wise symbol, and
the elements of a union are available (`Avail`). -/
def Orig (sT sF : GState Sig) (t : Sig.GTerm) : Prop :=
  GFact.KD t ∈ sF.persistent ∨
    ((∀ g bs, t = .func g bs → registry.theory.argwise g = true →
        ∀ b ∈ bs, knowFact Sig b ∈ sT.persistent) ∧
      ∀ u ∈ ModuloTheory.unionSymbols registry, Spine.IsApp u t → ∀ e ∈ AC.bag u t,
        Avail registry sT sF u e)

/-- **The invariant of the simulation**: every term the textbook attacker knows is in normal form
and has an origin. -/
def Inv (sT sF : GState Sig) : Prop :=
  ∀ t, knowFact Sig t ∈ sT.persistent → registry.theory.normTerm t = t ∧ Orig registry sT sF t

variable {registry}

omit [ModuloTheory registry] [LawfulCarrier registry] in
theorem Avail.mono {sT sF sT' sF' : GState Sig} {u : Sig.FunSym} {e : Sig.GTerm}
    (h : Avail registry sT sF u e) (hT : sT.persistent ⊆ sT'.persistent)
    (hF : sF.persistent ⊆ sF'.persistent) : Avail registry sT' sF' u e :=
  h.imp (fun h => hT h) fun ⟨w, hw, hn, he⟩ => ⟨w, hF hw, hn, he⟩

omit [LawfulCarrier registry] in
theorem Orig.mono {sT sF sT' sF' : GState Sig} {t : Sig.GTerm} (h : Orig registry sT sF t)
    (hT : sT.persistent ⊆ sT'.persistent) (hF : sF.persistent ⊆ sF'.persistent) :
    Orig registry sT' sF' t :=
  h.imp (fun h => hF h) fun ⟨ha, hu⟩ =>
    ⟨fun g bs h hg b hb => hT (ha g bs h hg b hb),
      fun u hu' happ e he => (hu u hu' happ e he).mono hT hF⟩

omit [LawfulCarrier registry] in
theorem Inv.init : Inv registry (initialState : GState Sig) initialState := by
  intro t ht
  simp [initialState] at ht

omit [LawfulCarrier registry] in
/-- A public name has no parts. -/
theorem Orig.const {sT sF : GState Sig} (c : String) : Orig registry sT sF (.const c) :=
  .inr ⟨fun _ _ h => (by cases h), fun _ _ h => absurd h (Spine.not_expApp_const c)⟩

omit [LawfulCarrier registry] in
/-- A fresh name has no parts. -/
theorem Orig.fresh {sT sF : GState Sig} (n : Nat) : Orig registry sT sF (.fresh n) :=
  .inr ⟨fun _ _ h => (by cases h), fun _ _ h => absurd h (Spine.not_expApp_fresh n)⟩

omit [LawfulCarrier registry] in
/-- A nullary application has no parts. -/
theorem Orig.nullary {sT sF : GState Sig} (c : Sig.FunSym) : Orig registry sT sF (.func c []) :=
  .inr ⟨fun _ _ h _ b hb => (by cases h; cases hb), fun _ _ h => by
    obtain ⟨_, _, h⟩ := h
    cases h⟩

/-- Two union symbols at the head of one term are one. -/
theorem isApp_unique {u u' : Sig.FunSym} {t : Sig.GTerm} (h : Spine.IsApp u t)
    (h' : Spine.IsApp u' t) : u' = u := by
  obtain ⟨a, b, rfl⟩ := h
  obtain ⟨a', b', h'⟩ := h'
  injection h' with h'
  exact h'.symm

end Origin

/-! ## The steps of the split attacker with destructor constructions -/

section Steps

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]
  {E : Equations Sig.toGTermSignature}

omit [ModuloTheory registry] [LawfulCarrier registry] in
/-- **`coerce` gives the `KU` of a term whose `KD` the attacker has.** -/
theorem coerce_block (hco : AttackerRules.coerce Sig ∈ registry.rules) {s : GState Sig}
    {x : Sig.GTerm} (hx : registry.theory.normTerm x = x) (hKD : GFact.KD x ∈ s.persistent) :
    ∃ blk s', KUBlock registry.withDestructorConstructions s blk s' ∧
      GFact.KU x ∈ s'.persistent := by
  let st : GStep Sig := ⟨AttackerRules.coerce Sig, fun _ => x, registry.theory⟩
  have hP : st.premise = {GFact.KD x} := by
    simp [st, GStep.premise, AttackerRules.coerce, evalT_KD', hx]
  have hQ : st.conclusion = {GFact.KU x} := by
    simp [st, GStep.conclusion, AttackerRules.coerce, evalT_KU', hx]
  refine ⟨[st], _, KUBlock.fire (registry.mem_withDestructorConstructions hco) rfl
    (by intro c hc; simp [st, AttackerRules.coerce] at hc)
    (by
      rw [hP]
      intro f hf
      rw [Multiset.mem_singleton] at hf
      subst hf
      exact ⟨rfl, hKD⟩)
    (by
      rw [hQ]
      intro f hf
      rw [Multiset.mem_singleton] at hf
      subst hf
      rfl)
    (by
      intro a ha
      obtain ⟨A, hA, rfl⟩ := GStep.mem_label.mp ha
      simp only [st, AttackerRules.coerce, List.mem_singleton] at hA
      subst hA
      simp [evalT_actKU', GAction.isKU]),
    mem_fire_conclusion (by rw [hQ]; exact Multiset.mem_singleton_self _) rfl⟩

omit [ModuloTheory registry] [LawfulCarrier registry] in
/-- **The union deconstruction takes `a` out of the union of `a` and `b`.** -/
theorem unionDecon_block {lr : GLawfulProtocolRule Sig} {u : Sig.FunSym}
    (hmem : lr ∈ registry.rules) (hr : lr.rule = AttackerRules.kdUnionRule Sig u)
    {s : GState Sig} {a b : Sig.GTerm}
    (hKD : GFact.KD (registry.theory.normTerm (.func u [a, b])) ∈ s.persistent) :
    ∃ blk s', KUBlock registry.withDestructorConstructions s blk s' ∧
      GFact.KD (registry.theory.normTerm a) ∈ s'.persistent := by
  let st : GStep Sig := ⟨lr, AttackerRules.unionVal a b, registry.theory⟩
  have hP : st.premise = {GFact.KD (registry.theory.normTerm (.func u [a, b]))} := by
    simp [st, GStep.premise, hr, AttackerRules.kdUnionRule, AttackerRules.unionVal, evalT_KD']
  have hQ : st.conclusion = {GFact.KD (registry.theory.normTerm a)} := by
    simp [st, GStep.conclusion, hr, AttackerRules.kdUnionRule, AttackerRules.unionVal, evalT_KD']
  refine ⟨[st], _, KUBlock.fire (registry.mem_withDestructorConstructions hmem) rfl
    (by intro c hc; simp [st, hr, AttackerRules.kdUnionRule] at hc)
    (by
      rw [hP]
      intro f hf
      rw [Multiset.mem_singleton] at hf
      subst hf
      exact ⟨rfl, hKD⟩)
    (by
      rw [hQ]
      intro f hf
      rw [Multiset.mem_singleton] at hf
      subst hf
      rfl)
    (by
      intro a ha
      obtain ⟨A, hA, -⟩ := GStep.mem_label.mp ha
      simp [st, hr, AttackerRules.kdUnionRule] at hA),
    mem_fire_conclusion (by rw [hQ]; exact Multiset.mem_singleton_self _) rfl⟩

variable (hok : Ok registry E) {D : DestructorRules Sig.toGTermSignature}
  (hU : UnionRequirements registry D)
include hok hU

/-- **The split attacker with destructor constructions learns an element he can take out**: from the
textbook attacker's knowledge, or out of a union whose `KD` he has. -/
theorem avail_block {u : Sig.FunSym} (hu : u ∈ ModuloTheory.unionSymbols registry)
    {sT s : GState Sig}
    (hrel : Rel (toSplit Sig) sT s) {e : Sig.GTerm} (hav : Avail registry sT s u e) :
    ∃ blk s', KUBlock registry.withDestructorConstructions s blk s' ∧
      GFact.KU e ∈ s'.persistent ∧
      (knowFact Sig e ∈ sT.persistent ∨ GFact.KD e ∈ s'.persistent) := by
  rcases hav with hK | ⟨w, hKD, hw, he⟩
  · exact ⟨[], s, .refl _, by simpa using hrel.2 _ hK, .inl hK⟩
  · have hc := hU.carrier u hu
    have hen : registry.theory.normTerm e = e := (hc.elem w e hw he).1
    obtain ⟨blk₁, s₁, hb₁, hKDe⟩ : ∃ blk s', KUBlock registry.withDestructorConstructions s blk s' ∧
        GFact.KD e ∈ s'.persistent := by
      by_cases happ : Spine.IsApp u w
      · obtain ⟨lr, hlr, hr⟩ := (hU.union_parts hu).2.2.2
        obtain ⟨blk, s', hb, hk⟩ := unionDecon_block hlr hr (s := s) (a := e)
          (b := AC.comb u ((AC.bag u w).erase e)) (by rw [hc.takeOut w e hw happ he]; exact hKD)
        exact ⟨blk, s', hb, by rwa [hen] at hk⟩
      · rw [AC.bag_of_not_app u happ, List.mem_singleton] at he
        subst he
        exact ⟨[], s, .refl _, hKD⟩
    obtain ⟨blk₂, s₂, hb₂, hKU⟩ := coerce_block hok.coerce hen hKDe
    exact ⟨blk₁ ++ blk₂, s₂, hb₁.trans hb₂, hKU, .inr (hb₂.2.2.1 hKDe)⟩

/-- **The split attacker with destructor constructions learns every element of a list he can take
out.** -/
theorem avail_blocks {u : Sig.FunSym} (hu : u ∈ ModuloTheory.unionSymbols registry)
    {sT : GState Sig} :
    ∀ (l : List Sig.GTerm) (s : GState Sig), Rel (toSplit Sig) sT s →
      (∀ e ∈ l, Avail registry sT s u e) →
      ∃ blk s', KUBlock registry.withDestructorConstructions s blk s' ∧
        ∀ e ∈ l, GFact.KU e ∈ s'.persistent ∧
          (knowFact Sig e ∈ sT.persistent ∨ GFact.KD e ∈ s'.persistent)
  | [], s, _, _ => ⟨[], s, .refl _, by simp⟩
  | e :: l, s, hrel, hav => by
      obtain ⟨b₁, s₁, h₁, hKU, hor⟩ := avail_block hok hU hu hrel (hav e (by simp))
      obtain ⟨b₂, s₂, h₂, hall⟩ := avail_blocks hu l s₁ (hrel.block h₁)
        (fun e' he' => (hav e' (by simp [he'])).mono (fun _ h => h) h₁.2.2.1)
      refine ⟨b₁ ++ b₂, s₂, h₁.trans h₂, ?_⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨h₂.2.2.1 hKU, hor.imp id fun h => h₂.2.2.1 h⟩
      · exact hall e' he'

/-- **The split attacker with destructor constructions builds a union from its elements**, by
constructions at the union symbol. -/
theorem build_block {u : Sig.FunSym} (hu : u ∈ ModuloTheory.unionSymbols registry) :
    ∀ x : Sig.GTerm, registry.theory.normTerm x = x → ∀ s : GState Sig,
      (∀ e ∈ AC.bag u x, GFact.KU e ∈ s.persistent) →
      ∃ blk s', KUBlock registry.withDestructorConstructions s blk s' ∧
        GFact.KU x ∈ s'.persistent := by
  have hc := hU.carrier u hu
  obtain ⟨hnd, -, har, -⟩ := hU.union_parts hu
  intro x
  induction x using GTerm.inductionOn with
  | fresh n =>
      intro _ s h
      exact ⟨[], s, .refl _, h _ (by rw [AC.bag_of_not_app u (Spine.not_expApp_fresh n)]; simp)⟩
  | const c =>
      intro _ s h
      exact ⟨[], s, .refl _, h _ (by rw [AC.bag_of_not_app u (Spine.not_expApp_const c)]; simp)⟩
  | func f args ih =>
      intro hx s h
      by_cases happ : Spine.IsApp u (.func f args)
      · obtain ⟨b, e, heq⟩ := happ
        injection heq with hf hargs
        obtain ⟨rfl, rfl⟩ : u = f ∧ args = [b, e] := ⟨hf.symm, hargs⟩
        have hbag : AC.bag u (.func u [b, e]) = AC.bag u b ++ [e] := by
          simp [AC.bag, Spine.spineOf_exp]
        obtain ⟨hbn, hen⟩ := hc.args_normal b e hx
        obtain ⟨blk₁, s₁, h₁, hKUb⟩ := ih b (by simp) hbn s
          (fun e' he' => h e' (by rw [hbag]; exact List.mem_append_left _ he'))
        have hKUe : GFact.KU e ∈ s₁.persistent := h₁.2.2.1 (h e (by rw [hbag]; simp))
        let st : GStep Sig := ⟨AttackerRules.kuApplyLawful Sig u, listValuation [b, e],
          registry.theory⟩
        have hP : st.premise = {GFact.KU b, GFact.KU e} := by
          simp [st, GStep.premise, AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule, har,
            listValuation, evalT_KU', hbn, hen, List.range_succ]
          rfl
        have hQ : st.conclusion = {GFact.KU (.func u [b, e])} := by
          simp [st, GStep.conclusion, AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule, har,
            listValuation, evalT_KU', hx, List.range_succ]
        have hfull : st.lawfulRule ∈ registry.withDestructorConstructions.rules :=
          registry.mem_withDestructorConstructions (hok.construction u hnd)
        refine ⟨blk₁ ++ [st], _, h₁.trans (KUBlock.fire hfull rfl
          (by intro c hc; simp [st, AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule] at hc)
          (by
            rw [hP]
            intro f hf
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hf
            rcases hf with rfl | rfl
            · exact ⟨rfl, hKUb⟩
            · exact ⟨rfl, hKUe⟩)
          (by
            rw [hQ]
            intro f hf
            rw [Multiset.mem_singleton] at hf
            subst hf
            rfl)
          (by
            intro a ha
            obtain ⟨A, hA, rfl⟩ := GStep.mem_label.mp ha
            simp only [st, AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule,
              List.mem_singleton] at hA
            subst hA
            simp [evalT_actKU', GAction.isKU])),
          mem_fire_conclusion (by rw [hQ]; exact Multiset.mem_singleton_self _) rfl⟩
      · exact ⟨[], s, .refl _, h _ (by rw [AC.bag_of_not_app u happ]; simp)⟩

end Steps

/-! ## The origin of an application -/

section Apply

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]
  {E : Equations Sig.toGTermSignature}
  (hok : Ok registry E) {D : DestructorRules Sig.toGTermSignature}
  (hU : UnionRequirements registry D)
include hok hU

omit hok in
/-- **An application of a symbol to known terms has an origin**, after at most one step of the split
attacker with destructor constructions: a union has the elements of its parts, an application of an
argument-wise symbol its arguments, one of another constructor no parts; a destructor that reduces
by an equation yields what the textbook attacker knows already, or what the equation's
deconstruction rule gives the split attacker with destructor constructions from the `KD` of the
argument. -/
theorem orig_apply {sT sF : GState Sig}
    (hrel : ∀ a, knowFact Sig a ∈ sT.persistent → GFact.KU a ∈ sF.persistent)
    (hinv : Inv registry sT sF) (f : Sig.FunSym) (as : List Sig.GTerm)
    (hn : ∀ a ∈ as, registry.theory.normTerm a = a)
    (hK : ∀ a ∈ as, knowFact Sig a ∈ sT.persistent) (hlen : as.length = Sig.funArity f) :
    ∃ blk sF', KUBlock registry.withDestructorConstructions sF blk sF' ∧
      Orig registry sT sF' (registry.theory.normTerm (.func f as)) := by
  set T := registry.theory with hT
  -- the elements of a known term are available
  have hparts : ∀ u ∈ ModuloTheory.unionSymbols registry, ∀ a ∈ as, ∀ e ∈ AC.bag u a,
      Avail registry sT sF u e := by
    intro u hu a ha e he
    rcases (hinv a (hK a ha)).2 with hKD | ⟨-, hel⟩
    · exact .inr ⟨a, hKD, hn a ha, he⟩
    · by_cases happ : Spine.IsApp u a
      · exact hel u hu happ e he
      · rw [AC.bag_of_not_app u happ, List.mem_singleton] at he
        subst he
        exact .inl (hK _ ha)
  by_cases hfu : f ∈ ModuloTheory.unionSymbols registry
  · -- a union: the elements of its parts
    have hc := hU.carrier f hfu
    obtain ⟨-, hfa, har, -⟩ := hU.union_parts hfu
    obtain ⟨a₁, a₂, rfl⟩ := List.length_eq_two.mp (hlen.trans har)
    have happ := hc.isApp a₁ a₂
    refine ⟨[], sF, .refl _, .inr ⟨?_, ?_⟩⟩
    · intro g bs hgb hg
      obtain ⟨x, y, hxy⟩ := happ
      rw [hxy] at hgb
      injection hgb with hgf
      rw [← hgf, hfa] at hg
      cases hg
    · intro u hu hu' e he
      obtain rfl := (isApp_unique happ hu').symm
      rcases (hc.mem_bag a₁ a₂ e).mp he with h | h
      · rw [hn a₁ (by simp)] at h
        exact hparts f hfu a₁ (by simp) e h
      · rw [hn a₂ (by simp)] at h
        exact hparts f hfu a₂ (by simp) e h
  by_cases hd : Sig.isDestructor f = true
  · -- a destructor
    rcases hU.normal.dest f hd as hn with hstuck | ⟨r, hr, -, σ, has, hrhs⟩
    · -- stuck: the application itself
      refine ⟨[], sF, .refl _, .inr ⟨?_, ?_⟩⟩
      · intro g bs hgb _ b hb
        rw [hstuck] at hgb
        injection hgb with _ hbs
        subst hbs
        exact hK b hb
      · intro u hu happ
        rw [hstuck] at happ
        obtain ⟨_, _, h⟩ := happ
        injection h with huf
        subst huf
        exact absurd hu hfu
    · rcases hU.shallow hr with hc | hc | ⟨g, ps, hfilt, hg, hps, lr, hlr, hlrr⟩
      · -- a public name
        obtain ⟨c, hc⟩ := hc
        refine ⟨[], sF, .refl _, ?_⟩
        rw [hrhs, hc]
        exact Orig.const c
      · -- a nullary application
        obtain ⟨c, hc⟩ := hc
        refine ⟨[], sF, .refl _, ?_⟩
        rw [hrhs, hc]
        exact Orig.nullary c
      · -- a direct argument of `g` in one argument of the equation
        have hcmem : GTermPattern.func g ps ∈ r.args := by
          have h : GTermPattern.func g ps ∈ r.args.filter (r.rhs.occursIn ·) := by
            rw [hfilt]; exact List.mem_singleton_self _
          exact (List.mem_filter.mp h).1
        set ac := (GTermPattern.func g ps).eval σ with hac
        have hacm : ac ∈ as := by rw [has]; exact List.mem_map_of_mem hcmem
        rcases (hinv ac (hK ac hacm)).2 with hKD | ⟨hargs, -⟩
        · -- the deconstruction rule of the equation, from the `KD` of the argument
          let st : GStep Sig := ⟨lr, σ, T⟩
          have hrhsn : T.normTerm (r.rhs.eval σ) = r.rhs.eval σ := by
            rw [← hrhs]; exact T.normTerm_idempotent _
          have hQ : st.conclusion = {GFact.KD (r.rhs.eval σ)} := by
            simp [st, GStep.conclusion, hlrr, AttackerRules.kdApplyRule, evalT_KD', hrhsn]
          have hprem : ∀ F ∈ st.premise, F.isPersistent = true ∧ F ∈ sF.persistent := by
            intro F hF
            obtain ⟨P, hP, rfl⟩ := GStep.mem_premise.mp hF
            simp only [st, hlrr, AttackerRules.kdApplyRule, List.mem_map] at hP
            obtain ⟨a, ha, rfl⟩ := hP
            have haσ : a.eval σ ∈ as := by rw [has]; exact List.mem_map_of_mem ha
            have han : T.normTerm (a.eval σ) = a.eval σ := hn _ haσ
            cases hocc : r.rhs.occursIn a with
            | true =>
                have hmem : a ∈ r.args.filter (r.rhs.occursIn ·) := List.mem_filter.mpr ⟨ha, hocc⟩
                rw [hfilt, List.mem_singleton] at hmem
                subst hmem
                simp only [↓reduceIte, evalT_KD']
                refine ⟨rfl, ?_⟩
                rw [show st.theory.normTerm ((GTermPattern.func g ps).eval st.valuation) = ac from
                  hn ac hacm]
                exact hKD
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, evalT_KU']
                rw [show st.theory.normTerm (a.eval st.valuation) = a.eval σ from han]
                exact ⟨rfl, hrel _ (hK _ haσ)⟩
          refine ⟨[st], _, KUBlock.fire (registry.mem_withDestructorConstructions hlr) rfl
            (by intro c hc; simp [st, hlrr, AttackerRules.kdApplyRule] at hc) hprem
            (by
              rw [hQ]
              intro F hF
              rw [Multiset.mem_singleton] at hF
              subst hF
              rfl)
            (by
              intro a ha
              obtain ⟨A, hA, -⟩ := GStep.mem_label.mp ha
              simp [st, hlrr, AttackerRules.kdApplyRule] at hA), .inl ?_⟩
          rw [hrhs]
          exact mem_fire_conclusion (by rw [hQ]; exact Multiset.mem_singleton_self _) rfl
        · -- the textbook attacker built the argument, and knows what the destructor yields
          have hK' : knowFact Sig (r.rhs.eval σ) ∈ sT.persistent :=
            hargs g (ps.map (·.eval σ)) (by simp [hac]) hg _ (List.mem_map_of_mem hps)
          refine ⟨[], sF, .refl _, ?_⟩
          rw [hrhs]
          exact (hinv _ hK').2
  · -- another symbol
    have hnd : Sig.isDestructor f = false := by simpa using hd
    obtain ⟨Th, G, hsw, hroots, hTh⟩ := hU.noCancel
    refine ⟨[], sF, .refl _, .inr ⟨?_, ?_⟩⟩
    · intro g bs hgb hg b hb
      cases hThf : Th f with
      | true =>
          rw [hTh g (hroots f hThf as g bs hgb)] at hg
          cases hg
      | false =>
          rcases hsw.ctor f hnd hThf as hn with hid | ⟨r, hr, -, σ, -, hr'⟩
          · rw [hid] at hgb
            injection hgb with _ hbs
            subst hbs
            exact hK b hb
          · -- a ground equation's right-hand side: a public name or a nullary application
            have hshape := (hsw.shape r hr).1
            rw [hr'] at hgb
            simp only [GRewriteRule.groundShapeB, Bool.and_eq_true] at hshape
            revert hgb
            cases hrr : r.rhs with
            | const c => intro hgb; simp at hgb
            | func c ps =>
                intro hgb
                rw [hrr] at hshape
                cases ps with
                | nil =>
                    simp only [GTermPattern.eval_func, List.map_nil] at hgb
                    injection hgb with _ hbs
                    subst hbs
                    cases hb
                | cons _ _ => simp at hshape
            | metaVar _ => intro _; rw [hrr] at hshape; simp at hshape
            | fresh _ => intro _; rw [hrr] at hshape; simp at hshape
    · intro u hu happ
      have hfu' := (hU.carrier u hu).roots f hnd as happ
      subst hfu'
      exact absurd hu hfu

end Apply

/-! ## The simulation -/

section Simulation

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]
  {E : Equations Sig.toGTermSignature}

/-- What a step adds to the attacker's knowledge is what it concludes. -/
theorem knowFact_post {R : GRuleRegistry Sig} [RegistryCarrier R]
    {s s' : GState Sig} {st : GStep Sig}
    (ht : GTransition R s st s') {t : Sig.GTerm} (h : knowFact Sig t ∈ s'.persistent) :
    knowFact Sig t ∈ s.persistent ∨ knowFact Sig t ∈ st.conclusion := by
  cases ht with
  | mk _ frame _ _ _ _ =>
    rcases Finset.mem_union.mp h with h | h
    · exact .inl h
    · exact .inr (mem_filterPersistent.mp h).1

/-- A persistent premise of a step is in the state before it. -/
theorem mem_pre_of_premise {R : GRuleRegistry Sig} [RegistryCarrier R]
    {s s' : GState Sig} {st : GStep Sig}
    (ht : GTransition R s st s') {f : GFact Sig} (hf : f ∈ st.premise)
    (hp : f.isPersistent = true) : f ∈ s.persistent := by
  cases ht with
  | mk _ frame _ _ _ hpers => exact hpers (mem_filterPersistent.mpr ⟨hf, hp⟩)

/-- **Only `fr` concludes `Fr` in the textbook registry**, with the side condition that the name
is fresh, under the union laws. -/
theorem textbook_freshPayloadCheck (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry] (hu : UnionLaws registry) :
    registry.textbook.freshPayloadCheck = true := by
  simp only [GRuleRegistry.freshPayloadCheck, List.all_eq_true]
  intro lr hlr fp hfp
  rcases registry.mem_textbook.mp hlr with h | h | ⟨-, hr⟩
  · rcases (mem_baseRules Sig).mp h with rfl | rfl | rfl | rfl | rfl | ⟨f, rfl⟩ <;>
      simp_all [TextbookAttacker.fr, recv, send, pub, fresh, apply, applyRule]
  · obtain ⟨u, hu⟩ := hu.takesApart h
    obtain ⟨x, y, -, -, -, hc, -⟩ := takeApart_shape hu
    simp_all
  · have hc := GProtocolRule.conclusionsProtocolOnly_of_valid (hr ▸ lr.valid)
    simp only [GProtocolRule.conclusionsProtocolOnly, List.all_eq_true] at hc
    have := hc fp hfp
    cases fp <;> simp_all

omit [LawfulCarrier registry] in
theorem Inv.mono_full {sT sF sF' : GState Sig} (h : Inv registry sT sF)
    (hF : sF.persistent ⊆ sF'.persistent) : Inv registry sT sF' :=
  fun t ht => ⟨(h t ht).1, (h t ht).2.mono (fun _ h => h) hF⟩

variable (hok : Ok registry E) {D : DestructorRules Sig.toGTermSignature}
  (hU : UnionRequirements registry D)
include hok hU

/-- **Taking a union apart is simulated by the split attacker with destructor constructions**,
keeping the invariant: a step of a rule `[K(u(?x, ?y))] --> [K(?x)]` at a union symbol `u`. -/
theorem simulate_takeApart {lr : GLawfulProtocolRule Sig} {u : Sig.FunSym} {a b : TermMetaId}
    (hu : u ∈ ModuloTheory.unionSymbols registry)
    (hp : lr.rule.premises = [.K (.func u [.metaVar a, .metaVar b])])
    {v : Sig.TermValuation} {sT sT' sF : GState Sig}
    (ht : GTransition registry.textbook sT ⟨lr, v, registry.theory⟩ sT')
    (hrel : Rel (toSplit Sig) sT sF) (hinv : Inv registry sT sF) :
    ∃ blk sF', KUBlock registry.withDestructorConstructions sF blk sF' ∧
      GFact.KU (registry.theory.normTerm (v a)) ∈ sF'.persistent ∧
      Orig registry sT sF' (registry.theory.normTerm (v a)) := by
  set T := registry.theory
  set w := T.normTerm (.func u [v a, v b]) with hw
  set x := T.normTerm (v a) with hx
  have hc := hU.carrier u hu
  obtain ⟨-, hua, -, hd⟩ := hU.union_parts hu
  have hxn : T.normTerm x = x := T.normTerm_idempotent _
  have hKw : knowFact Sig w ∈ sT.persistent :=
    mem_pre_of_premise ht (by simp [GStep.premise, hp, evalT_know, w]) rfl
  rcases (hinv w hKw).2 with hKD | ⟨-, hel⟩
  · -- the union deconstruction, and `coerce`
    obtain ⟨lr, hlr, hr⟩ := hd
    obtain ⟨blk₁, s₁, h₁, hKDx⟩ := unionDecon_block hlr hr (s := sF) (a := v a) (b := v b) hKD
    obtain ⟨blk₂, s₂, h₂, hKUx⟩ := coerce_block hok.coerce hxn hKDx
    exact ⟨blk₁ ++ blk₂, s₂, h₁.trans h₂, hKUx, .inl (h₂.2.2.1 hKDx)⟩
  · -- the elements of `x`, and the union of them
    have happw : Spine.IsApp u w := hc.isApp _ _
    have hsub : ∀ e ∈ AC.bag u x, e ∈ AC.bag u w := fun e he =>
      (hc.mem_bag (v a) (v b) e).mpr (.inl he)
    obtain ⟨blk₁, s₁, h₁, hall⟩ := avail_blocks hok hU hu (AC.bag u x) sF hrel
      (fun e he => hel u hu happw e (hsub e he))
    obtain ⟨blk₂, s₂, h₂, hKUx⟩ := build_block hok hU hu x hxn s₁ fun e he => (hall e he).1
    refine ⟨blk₁ ++ blk₂, s₂, h₁.trans h₂, hKUx, ?_⟩
    by_cases happ : Spine.IsApp u x
    · refine .inr ⟨?_, ?_⟩
      · intro g bs hgb hg
        obtain ⟨a, b, hab⟩ := happ
        rw [hab] at hgb
        injection hgb with hgu
        rw [← hgu, hua] at hg
        cases hg
      · intro u' _ happ' e he
        obtain rfl := (isApp_unique happ happ').symm
        exact (hel u hu happw e (hsub e he)).mono (fun _ h => h)
          (fun _ h => h₂.2.2.1 (h₁.2.2.1 h))
    · have hxx : x ∈ AC.bag u x := by rw [AC.bag_of_not_app u happ]; simp
      rcases (hall x hxx).2 with hK | hKD
      · exact (hinv x hK).2.mono (fun _ h => h) (fun _ h => h₂.2.2.1 (h₁.2.2.1 h))
      · exact .inl (h₂.2.2.1 hKD)

/-- **A step of the textbook registry over unions is simulated by steps of the registry with
destructor constructions**, keeping the relation of the runs and the invariant. -/
theorem simulate_union_step {pre : GDetailedTrace Sig} {sT sT' sF : GState Sig}
    {st : GStep Sig} (hpre : GSteps registry.textbook initialState pre sT)
    (ht : GTransition registry.textbook sT st sT') (hrel : Rel (toSplit Sig) sT sF)
    (hinv : Inv registry sT sF) :
    ∃ blk sF', GSteps registry.withDestructorConstructions sF blk sF' ∧
      Rel (toSplit Sig) sT' sF' ∧ Inv registry sT' sF' ∧
      blk.kuFreeLabels = GDetailedTrace.kuFreeLabels [st] := by
  have hsubT : sT.persistent ⊆ sT'.persistent := ht.persistent_subset
  -- the invariant after the step, from the origin of what the step concludes
  have finish : ∀ blk sF', GSteps registry.withDestructorConstructions sF blk sF' →
      Rel (toSplit Sig) sT' sF' →
      (∀ t, knowFact Sig t ∈ st.conclusion →
        registry.theory.normTerm t = t ∧ Orig registry sT' sF' t) →
      blk.kuFreeLabels = GDetailedTrace.kuFreeLabels [st] →
      ∃ blk sF', GSteps registry.withDestructorConstructions sF blk sF' ∧
        Rel (toSplit Sig) sT' sF' ∧ Inv registry sT' sF' ∧
        blk.kuFreeLabels = GDetailedTrace.kuFreeLabels [st] := by
    intro blk sF' hs hrel' hO hlab
    refine ⟨blk, sF', hs, hrel', fun t htk => ?_, hlab⟩
    rcases knowFact_post ht htk with h | h
    · obtain ⟨hn, ho⟩ := hinv t h
      exact ⟨hn, ho.mono hsubT hs.persistent_subset⟩
    · exact hO t h
  -- a step that concludes no knowledge
  have quiet : (∀ t, knowFact Sig t ∉ st.conclusion) →
      (st.lawfulRule ∈ baseRules Sig ∨
        (st.lawfulRule ∈ registry.rules ∧ st.lawfulRule.role = .protocol)) →
      ∃ blk sF', GSteps registry.withDestructorConstructions sF blk sF' ∧
        Rel (toSplit Sig) sT' sF' ∧ Inv registry sT' sF' ∧
        blk.kuFreeLabels = GDetailedTrace.kuFreeLabels [st] := by
    intro hno hcase
    obtain ⟨blk, sF', hs, hrel', hlab⟩ := simulate_textbook_step_of hok hcase ht hrel
    exact finish blk sF' hs hrel' (fun t h => absurd h (hno t)) hlab
  -- a step that concludes one knowledge fact
  have single : ∀ t₀, st.conclusion = {knowFact Sig t₀} → ∀ t, knowFact Sig t ∈ st.conclusion →
      t = t₀ := by
    intro t₀ hc t h
    rw [hc, Multiset.mem_singleton] at h
    injection h
  have hth : st.theory = registry.theory := ht.theory_eq
  obtain ⟨lr, v, th⟩ := st
  simp only at hth
  subst hth
  set T := registry.theory with hT
  rcases registry.mem_textbook.mp ht.rule_mem with hA | hT | hP
  · rcases (mem_baseRules Sig).mp hA with rfl | rfl | rfl | rfl | rfl | ⟨f, rfl⟩
    · -- `fr`: no knowledge
      refine quiet (fun t h => ?_) (.inl hA)
      obtain ⟨C, hC, hCe⟩ := GStep.mem_conclusion.mp h
      simp only [TextbookAttacker.fr, List.mem_singleton] at hC
      subst hC
      simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms, knowFact] at hCe
    · -- `recv`: the split attacker with destructor constructions has the `KD`
      obtain ⟨blk, sF', hs, hrel', hKD, hlab⟩ := simulate_recv hok ht hrel
      refine finish blk sF' hs hrel' (fun t h => ?_) hlab
      obtain rfl := single (T.normTerm (v GTermPattern.x_id))
        (by simp [GStep.conclusion, recv, GTermPattern.x]) t h
      exact ⟨T.normTerm_idempotent _, .inl hKD⟩
    · -- `send`: no knowledge
      refine quiet (fun t h => ?_) (.inl hA)
      obtain ⟨C, hC, hCe⟩ := GStep.mem_conclusion.mp h
      simp only [send, List.mem_singleton] at hC
      subst hC
      simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms, knowFact] at hCe
    · -- `pub`: a public name
      obtain ⟨blk, sF', hs, hrel', hlab⟩ := simulate_textbook_step_of hok (.inl hA) ht hrel
      refine finish blk sF' hs hrel' (fun t h => ?_) hlab
      obtain rfl := single (T.normTerm (v GTermPattern.x_id))
        (by simp [GStep.conclusion, pub, GTermPattern.x]) t h
      have hside := ht.side (.isConst GTermPattern.x) (by simp [pub])
      simp only [GTermCondition.evalT] at hside
      refine ⟨T.normTerm_idempotent _, ?_⟩
      revert hside
      cases hc : T.normTerm ((GTermPattern.x : Sig.GTermPattern).eval v) with
      | const c =>
          intro _
          simp only [GTermPattern.x, GTermPattern.eval_metaVar] at hc
          rw [hc]
          exact Orig.const c
      | _ => intro hside; simp [GTerm.IsConst] at hside
    · -- `fresh`: a fresh name
      obtain ⟨blk, sF', hs, hrel', hlab⟩ := simulate_textbook_step_of hok (.inl hA) ht hrel
      refine finish blk sF' hs hrel' (fun t h => ?_) hlab
      obtain rfl := single (T.normTerm (v GTermPattern.x_id))
        (by simp [GStep.conclusion, fresh, GTermPattern.x]) t h
      have hFr : GFact.Fr (T.normTerm (v GTermPattern.x_id)) ∈ sT :=
        ht.premise_avail _ (by simp [GStep.premise, fresh, GTermPattern.x])
      have hf := reachable_Fr_isFresh registry.textbook
        (textbook_freshPayloadCheck registry (.inr ⟨D, hU⟩))
        (dt := pre) (i := pre.length) (by simpa using hpre) hFr
      refine ⟨T.normTerm_idempotent _, ?_⟩
      revert hf
      cases hc : T.normTerm (v GTermPattern.x_id) with
      | fresh n => intro _; exact Orig.fresh n
      | _ => intro hf; simp [GTerm.IsFresh] at hf
    · -- an application of `f`
      obtain ⟨blk₁, sF₁, hs₁, hrel₁, hlab₁⟩ := simulate_textbook_step_of hok (.inl hA) ht hrel
      set as := (List.range (Sig.funArity f)).map fun i => T.normTerm (v ⟨i⟩) with has
      have hnas : ∀ a ∈ as, T.normTerm a = a := by
        intro a ha
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
        exact T.normTerm_idempotent _
      have hKas : ∀ a ∈ as, knowFact Sig a ∈ sT.persistent := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
        exact mem_pre_of_premise ht (GStep.mem_premise.mpr ⟨GFactPattern.K (.metaVar ⟨i⟩),
          by simp [apply, applyRule, argPatterns]; exact List.mem_range.mp hi,
          by simp [evalT_know]⟩) rfl
      have hconc : (⟨apply Sig f, v, T⟩ : GStep Sig).conclusion =
          {knowFact Sig (T.normTerm (.func f as))} := by
        simp only [GStep.conclusion, apply, applyRule, List.map_cons, List.map_nil, evalT_know,
          GTermPattern.eval_func, argPatterns, List.map_map]
        congr 3
        exact T.normFunc_congr f _ _ (by simp [has, Function.comp_def, T.normTerm_idempotent])
      have hrelT : ∀ a, knowFact Sig a ∈ sT.persistent → GFact.KU a ∈ sF₁.persistent :=
        fun a ha => by simpa using hrel₁.2 _ (hsubT ha)
      obtain ⟨blk₂, sF₂, hb₂, hO⟩ := orig_apply hU hrelT (hinv.mono_full hs₁.persistent_subset)
        f as hnas hKas (by simp [has])
      refine finish (blk₁ ++ blk₂) sF₂ (hs₁.append hb₂.1) (hrel₁.block hb₂) (fun t h => ?_)
        (by rw [GDetailedTrace.kuFreeLabels_append, hlab₁, hb₂.kuFreeLabels, List.append_nil])
      obtain rfl := single _ hconc t h
      exact ⟨T.normTerm_idempotent _, hO.mono hsubT (fun _ h => h)⟩
  · -- taking a union apart
    replace hT : lr ∈ ModuloTheory.attackerRules registry := hT
    obtain ⟨u, hru⟩ := hU.takesApart hT
    obtain ⟨a, b, -, hp, ha, hc, -⟩ := takeApart_shape hru
    obtain ⟨blk, sF', hb, hKU, hO⟩ := simulate_takeApart hok hU
      (ModuloTheory.mem_unionSymbols.mpr ⟨lr, hT, hru⟩) hp ht hrel hinv
    have hconc : (⟨lr, v, T⟩ : GStep Sig).conclusion = {knowFact Sig (T.normTerm (v a))} := by
      simp [GStep.conclusion, hc, evalT_know]
    have hprem : (⟨lr, v, T⟩ : GStep Sig).premise =
        {knowFact Sig (T.normTerm (.func u [v a, v b]))} := by
      simp [GStep.premise, hp, evalT_know]
    have hsingle : ∀ t : Sig.GTerm, filterLinear ({knowFact Sig t} : Multiset (GFact Sig)) = 0 :=
      fun t => filterLinear_eq_zero fun f hf => by
        rw [Multiset.mem_singleton] at hf
        subst hf
        rfl
    have hrel' : Rel (toSplit Sig) sT' sF' :=
      Rel.persistent_step ht hrel hb.2.1 hb.2.2.1 (by rw [hprem]; exact hsingle _)
        (by rw [hconc]; exact hsingle _)
        (fun f hf _ => by
          rw [hconc, Multiset.mem_singleton] at hf
          subst hf
          simpa using hKU)
    refine finish blk sF' hb.1 hrel' (fun t h => ?_) (by
      rw [hb.kuFreeLabels, kuFreeLabels_of_silent (st := ⟨lr, v, T⟩) ha])
    obtain rfl := single _ hconc t h
    exact ⟨T.normTerm_idempotent _, hO.mono hsubT (fun _ h => h)⟩
  · -- a protocol rule: no knowledge
    refine quiet (fun t h => ?_) (.inr hP)
    obtain ⟨C, hC, hCe⟩ := GStep.mem_conclusion.mp h
    have hk := protocol_not_knowledge hP.2 C (List.mem_append_right _ hC)
    have := isKnowledge_evalT (T := T) (ρ := v) C
    rw [hk, hCe] at this
    simp [knowFact, GFact.isKnowledge] at this

/-- **The simulation of a run of the textbook registry over unions by a run of the registry with
destructor constructions**, with the same labels once `KU` actions and silent steps are dropped. -/
theorem simulate_union_run {dt : GDetailedTrace Sig} {sT : GState Sig}
    (h : GSteps registry.textbook initialState dt sT) :
    ∃ dt' sF, GSteps registry.withDestructorConstructions initialState dt' sF ∧
      Rel (toSplit Sig) sT sF ∧ Inv registry sT sF ∧ dt'.kuFreeLabels = dt.kuFreeLabels := by
  induction h with
  | refl => exact ⟨[], initialState, .refl _, Rel.init _, Inv.init, rfl⟩
  | @ext s' s'' dt st hprev hlast ih =>
      obtain ⟨dt', sF, h', hrel, hinv, hlab⟩ := ih
      obtain ⟨blk, sF', hblk, hrel', hinv', hlab'⟩ :=
        simulate_union_step hok hU hprev hlast hrel hinv
      refine ⟨dt' ++ blk, sF', h'.append hblk, hrel', hinv', ?_⟩
      rw [GDetailedTrace.kuFreeLabels_append, GDetailedTrace.kuFreeLabels_append, hlab, hlab']

/-- **Every trace of the textbook registry over unions is simulated by a trace of the registry with
destructor constructions**, with the same labels once `KU` actions and silent steps are dropped. -/
theorem simulate_union {dt : GDetailedTrace Sig} (h : registry.textbook.DetailedTraces dt) :
    ∃ dt', registry.withDestructorConstructions.DetailedTraces dt' ∧
      dt'.kuFreeLabels = dt.kuFreeLabels := by
  obtain ⟨sT, h⟩ := h
  obtain ⟨dt', sF, h', -, -, hlab⟩ := simulate_union_run hok hU h
  exact ⟨dt', ⟨sF, h'⟩, hlab⟩

end Simulation

/-- **Every trace of the textbook registry is simulated by a trace of the registry with destructor
constructions**, for a registry that meets the union laws (`UnionLaws`), with the same labels once
`KU` actions and silent steps are dropped. -/
theorem simulate_textbook_of_laws {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry]
    {E : Equations Sig.toGTermSignature} (hok : Ok registry E) (hu : UnionLaws registry)
    {dt : GDetailedTrace Sig} (h : registry.textbook.DetailedTraces dt) :
    ∃ dt', registry.withDestructorConstructions.DetailedTraces dt' ∧
      dt'.kuFreeLabels = dt.kuFreeLabels := by
  rcases hu with hnu | ⟨D, hU⟩
  · exact simulate_textbook hok hnu h
  · exact simulate_union hok hU h

end TextbookAttacker

end Tamalean.Metatheory
