module

public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Basic
public import Tamalean.Engine.Search.SolvedForm

/-!
# The layout's order follows the orderings of a leaf without a cycle

The construction lays the classes of a leaf's slots out in a depth-first order
(`SolvedForm.layoutOrder`), each after the classes the leaf orders before it.  The search's leaf
test closes a leaf whose orderings have a cycle (`cyclicOrder`), by another algorithm: it drops,
round by round, the orderings that nothing comes before, and looks at what is left
(`cycleCore`).  This file proves that the two agree: on a context the cycle closer leaves open,
the depth-first order lays out the class of every ordering's earlier slot before its later one's
(`layoutOrder_follows`).

* **The closer finds every cycle** (`cyclicCore_of_reach`): an ordering on a cycle has one on the
  cycle before it, so no round drops it; and the rounds end at a fixed point, where every
  ordering left has one before it.
* **Without a cycle the depth-first order is a linear extension** (`layoutOrder_good`): a class is
  laid out after every class before it, given fuel for the longest chain of classes, which the
  number of classes is, a chain having no class twice.  The bound is read off a potential: the
  number of classes that come before a class, which every ordering raises.  So an ordering the
  order does not follow lies on a cycle (`reach_of_layoutOrder`).

-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The rounds of the cycle closer -/

/-- A round keeps a sublist. -/
theorem cycleStep_length_le (es : List (Nat × Nat)) : (cycleStep es).length ≤ es.length :=
  List.length_filter_le _ _

/-- **The rounds end at a fixed point** when there are as many as orderings: a round that is no
fixed point drops one. -/
theorem cycleCore_fixed : ∀ (n : Nat) (es : List (Nat × Nat)), es.length ≤ n →
    (cycleStep (cycleCore n es)).length = (cycleCore n es).length
  | 0, es, h => by
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]
      rfl
  | n + 1, es, h => by
      unfold cycleCore
      dsimp only
      split
      · rename_i heq
        exact beq_iff_eq.mp heq
      · rename_i hne
        refine cycleCore_fixed n _ ?_
        have := cycleStep_length_le es
        have : (cycleStep es).length ≠ es.length := fun h' => hne (beq_iff_eq.mpr h')
        omega

/-- At a fixed point every ordering has one before it. -/
theorem pred_of_fixed {es : List (Nat × Nat)} (h : (cycleStep es).length = es.length) :
    ∀ e ∈ es, ∃ d ∈ es, d.2 = e.1 := by
  intro e he
  have := List.length_filter_eq_length_iff.mp h e he
  obtain ⟨d, hd, hde⟩ := List.any_eq_true.mp this
  exact ⟨d, hd, beq_iff_eq.mp hde⟩

/-- The relation of the orderings `es`: `x` before `y`. -/
def Ordered (es : List (Nat × Nat)) (x y : Nat) : Prop := (x, y) ∈ es

/-- An ordering on a cycle: its later class comes before its earlier one. -/
def OnCycle (es : List (Nat × Nat)) (e : Nat × Nat) : Prop :=
  Relation.TransGen (Ordered es) e.2 e.1

/-- An ordering on a cycle has one on the cycle before it. -/
theorem OnCycle.pred {es : List (Nat × Nat)} {e : Nat × Nat} (he : e ∈ es) (hc : OnCycle es e) :
    ∃ d ∈ es, d.2 = e.1 ∧ OnCycle es d := by
  obtain ⟨c, hbc, hca⟩ := Relation.TransGen.tail'_iff.mp hc
  exact ⟨(c, e.1), hca, rfl, Relation.TransGen.head' he hbc⟩

/-- A round keeps every ordering on a cycle. -/
theorem onCycle_mem_cycleStep {E es : List (Nat × Nat)}
    (h : ∀ e ∈ E, OnCycle E e → e ∈ es) : ∀ e ∈ E, OnCycle E e → e ∈ cycleStep es := by
  intro e he hc
  obtain ⟨d, hd, hde, hdc⟩ := hc.pred he
  exact List.mem_filter.mpr ⟨h e he hc, List.any_eq_true.mpr ⟨d, h d hd hdc, beq_iff_eq.mpr hde⟩⟩

/-- The rounds keep every ordering on a cycle. -/
theorem onCycle_mem_cycleCore {E : List (Nat × Nat)} :
    ∀ (n : Nat) (es : List (Nat × Nat)), (∀ e ∈ E, OnCycle E e → e ∈ es) →
      ∀ e ∈ E, OnCycle E e → e ∈ cycleCore n es
  | 0, _, h => h
  | n + 1, es, h => by
      unfold cycleCore
      dsimp only
      split
      · exact h
      · exact onCycle_mem_cycleCore n _ (onCycle_mem_cycleStep h)

/-- **The closer finds every cycle**: where a class comes before itself, the closer's core is
not empty, and every ordering in it has one before it. -/
theorem cyclicCore_of_reach {E : List (Nat × Nat)} {x : Nat}
    (hx : Relation.TransGen (Ordered E) x x) :
    let core := cycleCore E.length E
    (!core.isEmpty && core.all fun e => core.any fun d => d.2 == e.1) = true := by
  intro core
  have hall : ∀ e ∈ core, ∃ d ∈ core, d.2 = e.1 :=
    pred_of_fixed (cycleCore_fixed E.length E (Nat.le_refl _))
  -- an ordering of the cycle through `x`
  obtain ⟨e, he, hc⟩ : ∃ e ∈ E, OnCycle E e := by
    obtain ⟨z, hxz, hzx⟩ := Relation.TransGen.head'_iff.mp hx
    exact ⟨(x, z), hxz, Relation.TransGen.trans_right hzx hx⟩
  have hcore := onCycle_mem_cycleCore E.length E (fun e he _ => he) e he hc
  rw [Bool.and_eq_true]
  refine ⟨?_, List.all_eq_true.mpr fun e he => ?_⟩
  · show (!(cycleCore E.length E).isEmpty) = true
    cases hc : cycleCore E.length E with
    | nil => rw [hc] at hcore; cases hcore
    | cons _ _ => rfl
  · obtain ⟨d, hd, hde⟩ := hall e he
    exact List.any_eq_true.mpr ⟨d, hd, beq_iff_eq.mpr hde⟩

/-! ## The depth-first order -/

/-- **An order the orderings `E` are laid out by**: every class in it comes after every class
`E` orders before it, which is in it too. -/
def Laid (E : List (Nat × Nat)) (O : List Nat) : Prop :=
  ∀ y ∈ O, ∀ x, (x, y) ∈ E → x ∈ O ∧ O.idxOf x < O.idxOf y

/-- Appending a class whose predecessors are all laid out keeps an order laid out. -/
theorem Laid.append {E : List (Nat × Nat)} {O : List Nat} {r : Nat} (hO : Laid E O)
    (hr : r ∉ O) (hp : ∀ x, (x, r) ∈ E → x ∈ O) : Laid E (O ++ [r]) := by
  intro y hy x hxy
  have hidx : ∀ z ∈ O, (O ++ [r]).idxOf z = O.idxOf z := fun z hz =>
    List.idxOf_append_of_mem hz
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨hx, hlt⟩ := hO y hy x hxy
    refine ⟨List.mem_append_left _ hx, ?_⟩
    rw [hidx x hx, hidx y hy]
    exact hlt
  · rw [List.mem_singleton.mp hy] at hxy ⊢
    have hx := hp x hxy
    refine ⟨List.mem_append_left _ hx, ?_⟩
    rw [hidx x hx, List.idxOf_append_of_notMem hr, List.idxOf_cons_self]
    simpa using List.idxOf_lt_length_of_mem hx

/-- The invariant of the depth-first visit: the order is laid out, has no class twice, and
extends the order it started from. -/
structure VisitInv (E : List (Nat × Nat)) (O O' : List Nat) : Prop where
  laid : Laid E O'
  nodup : O'.Nodup
  isPrefix : O <+: O'

/-- **The depth-first visit lays a class out**, after the classes before it, given a potential
`h` that every ordering raises and fuel above the class's potential. -/
theorem visit_spec {E : List (Nat × Nat)} {h : Nat → Nat}
    (hh : ∀ x y, (x, y) ∈ E → h x < h y) :
    ∀ (fuel r : Nat) (O : List Nat), h r < fuel → Laid E O → O.Nodup →
      VisitInv E O (visit E fuel r O) ∧ r ∈ visit E fuel r O
  | 0, _, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, r, O, hf, hO, hn => by
      unfold visit
      split
      · rename_i hr
        exact ⟨⟨hO, hn, List.prefix_refl _⟩, List.contains_iff_mem.mp hr⟩
      · rename_i hr
        dsimp only
        -- the predecessors, each visited with one less fuel
        have hfold : ∀ (ps : List Nat) (O₀ : List Nat), (∀ p ∈ ps, (p, r) ∈ E) →
            Laid E O₀ → O₀.Nodup →
            VisitInv E O₀ (ps.foldl (fun order p => visit E fuel p order) O₀) ∧
              ∀ p ∈ ps, p ∈ ps.foldl (fun order p => visit E fuel p order) O₀ := by
          intro ps
          induction ps with
          | nil => intro O₀ _ hO₀ hn₀; exact ⟨⟨hO₀, hn₀, List.prefix_refl _⟩, nofun⟩
          | cons p ps ih =>
              intro O₀ hps hO₀ hn₀
              have hp := hps p List.mem_cons_self
              have hfp : h p < fuel := by have := hh p r hp; omega
              obtain ⟨⟨hl₁, hn₁, hpre₁⟩, hm₁⟩ := visit_spec hh fuel p O₀ hfp hO₀ hn₀
              obtain ⟨⟨hl₂, hn₂, hpre₂⟩, hm₂⟩ :=
                ih _ (fun q hq => hps q (List.mem_cons_of_mem _ hq)) hl₁ hn₁
              refine ⟨⟨hl₂, hn₂, hpre₁.trans hpre₂⟩, ?_⟩
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq
              · exact hpre₂.subset hm₁
              · exact hm₂ q hq
        have hpreds : ∀ p ∈ sortLE ((E.filter (·.2 == r)).map (·.1)), (p, r) ∈ E := by
          intro p hp
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp (mem_sortLE.mp hp)
          obtain ⟨he, her⟩ := List.mem_filter.mp he
          rw [← beq_iff_eq.mp her]
          exact he
        obtain ⟨⟨hl, hn', hpre⟩, hall⟩ := hfold _ O hpreds hO hn
        split
        · rename_i hr'
          exact ⟨⟨hl, hn', hpre⟩, List.contains_iff_mem.mp hr'⟩
        · rename_i hr'
          have hr'' : r ∉ (sortLE ((E.filter (·.2 == r)).map (·.1))).foldl
              (fun order p => visit E fuel p order) O := fun h => hr' (List.contains_iff_mem.mpr h)
          refine ⟨⟨hl.append hr'' fun x hx => hall x ?_, ?_, hpre.trans (List.prefix_append _ _)⟩,
            List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
          · exact mem_sortLE.mpr (List.mem_map.mpr
              ⟨(x, r), List.mem_filter.mpr ⟨hx, beq_self_eq_true r⟩, rfl⟩)
          · exact List.nodup_append.mpr ⟨hn', by simp, fun a ha b hb hab => by
              rw [List.mem_singleton.mp hb] at hab
              exact hr'' (hab ▸ ha)⟩

/-- **The depth-first order is laid out and has every class it starts from**, given a potential
that every ordering raises, below the number of classes plus one. -/
theorem layoutOrder_good {E : List (Nat × Nat)} {reps : List Nat} {h : Nat → Nat}
    (hh : ∀ x y, (x, y) ∈ E → h x < h y) (hb : ∀ r ∈ reps, h r < reps.length + 1) :
    Laid E (layoutOrder reps E) ∧ ∀ r ∈ reps, r ∈ layoutOrder reps E := by
  unfold layoutOrder
  dsimp only
  have key : ∀ (rs : List Nat) (O : List Nat), (∀ r ∈ rs, r ∈ reps) → Laid E O → O.Nodup →
      VisitInv E O (rs.foldl (fun order r => visit E (reps.length + 1) r order) O) ∧
        ∀ r ∈ rs, r ∈ rs.foldl (fun order r => visit E (reps.length + 1) r order) O := by
    intro rs
    induction rs with
    | nil => intro O _ hO hn; exact ⟨⟨hO, hn, List.prefix_refl _⟩, nofun⟩
    | cons r rs ih =>
        intro O hrs hO hn
        obtain ⟨⟨hl₁, hn₁, hpre₁⟩, hm₁⟩ :=
          visit_spec hh (reps.length + 1) r O (hb r (hrs r List.mem_cons_self)) hO hn
        obtain ⟨⟨hl₂, hn₂, hpre₂⟩, hm₂⟩ :=
          ih _ (fun q hq => hrs q (List.mem_cons_of_mem _ hq)) hl₁ hn₁
        refine ⟨⟨hl₂, hn₂, hpre₁.trans hpre₂⟩, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hpre₂.subset hm₁
        · exact hm₂ q hq
  have hsub : ∀ r ∈ reps.filter (fun r => !E.any (·.1 == r)) ++ reps, r ∈ reps := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (List.mem_filter.mp hr).1
    · exact hr
  obtain ⟨⟨hl, -, -⟩, hall⟩ := key _ [] hsub (fun _ h => nomatch h) List.nodup_nil
  exact ⟨hl, fun r hr => hall r (List.mem_append_right _ hr)⟩

/-! ## A potential that every ordering raises -/

/-- A filter keeps fewer elements than a weaker one that keeps one more. -/
theorem length_filter_lt {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = true → q a = true) → (∃ a ∈ l, q a = true ∧ p a = false) →
      (l.filter p).length < (l.filter q).length
  | [], _, ⟨_, ha, _⟩ => absurd ha List.not_mem_nil
  | a :: l, hpq, ⟨b, hb, hqb, hpb⟩ => by
      have hpq' : ∀ c ∈ l, p c = true → q c = true := fun c hc => hpq c (List.mem_cons_of_mem _ hc)
      have hle : (l.filter p).length ≤ (l.filter q).length :=
        by
          rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
          exact List.countP_mono_left hpq'
      rcases List.mem_cons.mp hb with rfl | hb
      · simp only [List.filter_cons, hqb, hpb, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · have := length_filter_lt hpq' ⟨b, hb, hqb, hpb⟩
        cases hpa : p a
        · cases hqa : q a <;> simp [hpa, hqa] <;> omega
        · simp [hpa, hpq a List.mem_cons_self hpa]
          omega
termination_by l => l.length

open Classical in
/-- The number of classes of `reps` that come before `y`, each as often as `reps` has it. -/
noncomputable def potential (E : List (Nat × Nat)) (reps : List Nat) (y : Nat) : Nat :=
  (reps.filter fun z => decide (Relation.TransGen (Ordered E) z y)).length

open Classical in
/-- **Every ordering raises the potential**, where no class comes before itself and every class
an ordering names is one of `reps`. -/
theorem potential_lt {E : List (Nat × Nat)} {reps : List Nat}
    (hacyc : ∀ x, ¬ Relation.TransGen (Ordered E) x x) (hrep : ∀ x y, (x, y) ∈ E → x ∈ reps)
    {x y : Nat} (hxy : (x, y) ∈ E) : potential E reps x < potential E reps y := by
  unfold potential
  refine length_filter_lt (fun z _ hz => ?_) ⟨x, hrep x y hxy, ?_, ?_⟩
  · exact decide_eq_true ((of_decide_eq_true hz).tail hxy)
  · exact decide_eq_true (.single hxy)
  · exact decide_eq_false (hacyc x)

/-- The potential is at most the number of classes. -/
theorem potential_le (E : List (Nat × Nat)) (reps : List Nat) (y : Nat) :
    potential E reps y ≤ reps.length :=
  List.length_filter_le _ _

/-- **An ordering the depth-first order does not follow lies on a cycle**: otherwise the number
of classes before a class is a potential that every ordering raises, below the number of
classes plus one, and the order is laid out. -/
theorem reach_of_layoutOrder {E : List (Nat × Nat)} {reps : List Nat}
    (hrep : ∀ x y, (x, y) ∈ E → x ∈ reps ∧ y ∈ reps) {a b : Nat} (hab : (a, b) ∈ E)
    (hlt : ¬ (layoutOrder reps E).idxOf a < (layoutOrder reps E).idxOf b) :
    ∃ x, Relation.TransGen (Ordered E) x x := by
  refine Classical.byContradiction fun hno => hlt ?_
  have hacyc : ∀ x, ¬ Relation.TransGen (Ordered E) x x := fun x hx => hno ⟨x, hx⟩
  obtain ⟨hl, hall⟩ := layoutOrder_good (h := potential E reps)
    (fun x y hxy => potential_lt hacyc (fun x y h => (hrep x y h).1) hxy)
    (fun r _ => Nat.lt_succ_of_le (potential_le E reps r))
  exact (hl b (hall b (hrep a b hab).2) a hab).2

/-! ## The orderings of a context -/

/-- The classes of the two slots of an ordering are among those the layout lays out. -/
theorem mem_classReps_of_classOrderings {ctx : Ctx Sig} {x y : Nat}
    (h : (x, y) ∈ classOrderings ctx) :
    x ∈ classReps ctx (slotClasses ctx) ∧ y ∈ classReps ctx (slotClasses ctx) := by
  unfold classOrderings at h
  obtain ⟨c, hc, hcxy⟩ := List.mem_filterMap.mp h
  split at hcxy
  · rename_i s t
    simp only [Option.some.injEq, Prod.mk.injEq] at hcxy
    obtain ⟨rfl, rfl⟩ := hcxy
    have hs : ∀ u ∈ [s, t],
        classRep (slotClasses ctx) u.val ∈ classReps ctx (slotClasses ctx) :=
      fun u hu => mem_sortLE.mpr (List.mem_eraseDups.mpr (List.mem_map.mpr
        ⟨u, List.mem_flatMap.mpr ⟨_, hc, by simpa [Constraint.timeMetas, NNFFormula.timeMetas,
          NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas, Constraint.freeSlots, NNFFormula.freeTimeMetas] using hu⟩, rfl⟩))
    exact ⟨hs _ (by simp), hs _ (by simp)⟩
  · cases hcxy

/-- **The layout follows every ordering of a context the cycle closer leaves open**: the
depth-first order of classes `reps` that has the classes of the context's orderings
(`layoutOrder`, as the construction takes it, over `classEdges`; the classes of the leaf's slots,
`mem_classReps_of_classOrderings`) lays the class of an ordering's earlier slot out before its
later one's.  An
ordering it does not follow lies on a cycle (`reach_of_layoutOrder`), which the closer finds
(`cyclicCore_of_reach`). -/
theorem layoutOrder_follows {ctx : Ctx Sig} (hc : cyclicOrder ctx = false) {reps : List Nat}
    (hreps : ∀ x y, (x, y) ∈ classOrderings ctx → x ∈ reps ∧ y ∈ reps) {a b : Nat}
    (hab : (a, b) ∈ classEdges ctx) :
    (layoutOrder reps (classEdges ctx)).idxOf a <
      (layoutOrder reps (classEdges ctx)).idxOf b := by
  refine Classical.byContradiction fun hlt => ?_
  obtain ⟨x, hx⟩ := reach_of_layoutOrder
    (fun x y hxy => hreps x y (List.mem_eraseDups.mp hxy)) hab hlt
  have hx' : Relation.TransGen (Ordered (classOrderings ctx)) x x :=
    Relation.TransGen.mono (fun _ _ huw => List.mem_eraseDups.mp huw) x x hx
  have := cyclicCore_of_reach hx'
  unfold cyclicOrder at hc
  simp only at hc
  rw [this] at hc
  cases hc

end Tamalean.Metatheory.Refutation.SolvedForm
