module

public import Tamalean.Metatheory.Search.GuardsModuloDefs
public import Tamalean.Metatheory.Search.Invariant.RenameSim
public import Tamalean.Metatheory.Search.Invariant.GuardsArgwise
import Tamalean.Metatheory.Search.Invariant.Unifiers
import Tamalean.Metatheory.Search.SearchInstances

/-!
# A guarded universal with its binders renamed apart

Over a carrier matched modulo the theory the saturation matches a universal's guards with its
binders renamed to names above every name of the leaf and of the universal (`Guarded.apart`,
`Guarded.toMatch`), and reads the bindings back under the binders' names (`bindingsBack`).  This
file proves that the renamed universal is the universal read under other names, so that the
proofs of the saturation's matches read it in place of the universal:

* its binders are no variable of the leaf (`bindersApart_apart`), from a bound on the leaf's
  variables, which the supply of a leaf the search reaches gives;
* its guards hold, and the leaf observes their actions, at the binders' values under the new
  names (`GuardsHoldAt.apart`, `GuardsObservedAt.apart`);
* the scope's symbolic run reads it as it reads the universal (`argwiseB_apart`), and its equation
  guards bind its binders as the universal's do (`GuardedBinds.apart`);
* the bindings read back bind each binder to what the match binds its new name to
  (`lookup_bindingsBack`).

The facts about the guards' syntax are those of a one-to-one renaming of every variable
(`Guarded.mapVars`, `guardedOf_mapVars`, `argwiseB_rename`): the renaming apart is one on the
variables of a universal below the base (`apart_eq_mapVars`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Renamed atoms -/

/-- The variables of a renamed atom are its variables renamed. -/
theorem FormulaAtom.termMetas_rename (f : TermMetaId → TermMetaId) (e : FormulaAtom Sig) :
    (e.subst (fun m => .metaVar (f m)) id).toTrace.termMetas = e.toTrace.termMetas.map f := by
  cases e with
  | action G i =>
      simp [FormulaAtom.subst, FormulaAtom.toTrace, TraceFormula.termMetas,
        GActionPattern.metas_rename]
  | mEq s t =>
      simp [FormulaAtom.subst, FormulaAtom.toTrace, TraceFormula.termMetas,
        GTermPattern.metas_rename]
  | _ => rfl

/-! ## Renaming apart -/

section Apart

variable {xs : List TermMetaId} {k : Nat}

theorem apartName_of_mem {m : TermMetaId} (h : m ∈ xs) :
    Guarded.apartName xs k m = ⟨m.val + k⟩ := by
  unfold Guarded.apartName
  rw [ite_eq_left (List.contains_iff_mem.mpr h)]

theorem apartName_of_not_mem {m : TermMetaId} (h : m ∉ xs) : Guarded.apartName xs k m = m := by
  have hc : ¬ xs.contains m = true := fun hc => h (List.contains_iff_mem.mp hc)
  unfold Guarded.apartName
  rw [ite_eq_right hc]

/-- **The renaming apart as a one-to-one renaming of every variable**: each binder `x` of `xs`
swapped with `x + k`. -/
@[expose] def apartSwap (xs : List TermMetaId) (k : Nat) (m : TermMetaId) : TermMetaId :=
  if m ∈ xs then ⟨m.val + k⟩
  else if k ≤ m.val ∧ (⟨m.val - k⟩ : TermMetaId) ∈ xs then ⟨m.val - k⟩ else m

/-- Where the binders are below `k`, the swap undoes itself. -/
theorem apartSwap_apartSwap (hxs : ∀ x ∈ xs, x.val < k) (m : TermMetaId) :
    apartSwap xs k (apartSwap xs k m) = m := by
  obtain ⟨v⟩ := m
  by_cases hm : (⟨v⟩ : TermMetaId) ∈ xs
  · have hn : (⟨v + k⟩ : TermMetaId) ∉ xs := fun h =>
      absurd (hxs _ h) (by show ¬ (v + k < k); omega)
    have h1 : apartSwap xs k ⟨v⟩ = ⟨v + k⟩ := by unfold apartSwap; rw [ite_eq_left hm]
    have hs : k ≤ v + k ∧ (⟨v + k - k⟩ : TermMetaId) ∈ xs := by
      refine ⟨Nat.le_add_left k v, ?_⟩
      rwa [Nat.add_sub_cancel]
    rw [h1]
    unfold apartSwap
    rw [ite_eq_right hn, ite_eq_left hs, Nat.add_sub_cancel]
  · by_cases hs : k ≤ v ∧ (⟨v - k⟩ : TermMetaId) ∈ xs
    · have h1 : apartSwap xs k ⟨v⟩ = ⟨v - k⟩ := by
        unfold apartSwap; rw [ite_eq_right hm, ite_eq_left hs]
      rw [h1]
      unfold apartSwap
      rw [ite_eq_left hs.2, Nat.sub_add_cancel hs.1]
    · have h1 : apartSwap xs k ⟨v⟩ = ⟨v⟩ := by
        unfold apartSwap; rw [ite_eq_right hm, ite_eq_right hs]
      rw [h1, h1]

/-- Where the binders are below `k`, the swap is one to one. -/
theorem apartSwap_injective (hxs : ∀ x ∈ xs, x.val < k) : Function.Injective (apartSwap xs k) :=
  fun a b h => by
    rw [← apartSwap_apartSwap hxs a, h, apartSwap_apartSwap hxs b]

/-- **The swap renames a binder, and a variable below `k`, as the renaming apart does.** -/
theorem apartSwap_eq {m : TermMetaId} (hm : m ∈ xs ∨ m.val < k) :
    apartSwap xs k m = Guarded.apartName xs k m := by
  by_cases hmx : m ∈ xs
  · unfold apartSwap
    rw [ite_eq_left hmx, apartName_of_mem hmx]
  · have hlt := hm.resolve_left hmx
    have hs : ¬ (k ≤ m.val ∧ (⟨m.val - k⟩ : TermMetaId) ∈ xs) := fun h =>
      absurd h.1 (by omega)
    unfold apartSwap
    rw [ite_eq_right hmx, ite_eq_right hs, apartName_of_not_mem hmx]

end Apart

/-- **Every variable of the guarded universal is below `k`**: its binders, and the variables of its
guards and equation guards. -/
@[expose] def _root_.Tamalean.Engine.Refutation.Search.Guarded.Below (k : Nat) (g : Guarded Sig) :
    Prop :=
  (∀ x ∈ g.xs, x.val < k) ∧ (∀ p ∈ g.guards, ∀ m ∈ p.1.metas, m.val < k) ∧
    ∀ e ∈ g.eqs, ∀ m ∈ e.toTrace.termMetas, m.val < k

/-- **A universal whose variables are below `k` has its guarded form's below `k`.** -/
theorem below_of_guardedOf {φ : NNFFormula Sig} {g : Guarded Sig} (hg : guardedOf φ = some g)
    {k : Nat} (hk : ∀ m ∈ φ.termMetas, m.val < k) : g.Below k := by
  obtain ⟨-, -, -, hgd, hge⟩ := guardedOf_spec hg
  have hbody : ∀ d ∈ φ.peelAll.2.2.disjuncts, ∀ m ∈ d.termMetas, m.val < k :=
    fun d hd m hm => hk m (termMetas_peelAllAux φ [] [] m (termMetas_of_mem_disjuncts hd m hm))
  have hguard : ∀ p ∈ g.guards, ∀ m ∈ p.1.metas, m.val < k := fun p hp m hm =>
    hbody _ (hgd p hp) m (by
      simpa [NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.termMetas] using hm)
  have heq : ∀ e ∈ g.eqs, ∀ m ∈ e.toTrace.termMetas, m.val < k := fun e he m hm =>
    hbody _ (hge e he) m (by
      simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas] using hm)
  refine ⟨fun x hx => ?_, hguard, heq⟩
  rcases (binders_of_guardedOf hg).1 x hx with h | h
  · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp h
    exact hguard p hp x hxp
  · obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp h
    exact heq e he x (mem_toTrace_termMetas_of_eqTermMetas hxe)

/-- An atom with variables below `k` is renamed apart as the swap renames it. -/
theorem FormulaAtom.subst_apartName {xs : List TermMetaId} {k : Nat} {e : FormulaAtom Sig}
    (he : ∀ m ∈ e.toTrace.termMetas, m.val < k) :
    e.subst (fun m => .metaVar (Guarded.apartName xs k m)) id = e.mapVars (apartSwap xs k) id := by
  rw [FormulaAtom.mapVars_eq_subst]
  cases e with
  | action G i =>
      simp only [FormulaAtom.subst]
      congr 1
      exact GActionPattern.subst_congr G fun m hm => by
        rw [apartSwap_eq (.inr (he m (by
          simpa [FormulaAtom.toTrace, TraceFormula.termMetas] using hm)))]
  | mEq s t =>
      simp only [FormulaAtom.subst]
      congr 1
      · exact GTermPattern.subst_congr s fun m hm => by
          rw [apartSwap_eq (.inr (he m (by
            simp [FormulaAtom.toTrace, TraceFormula.termMetas, hm])))]
      · exact GTermPattern.subst_congr t fun m hm => by
          rw [apartSwap_eq (.inr (he m (by
            simp [FormulaAtom.toTrace, TraceFormula.termMetas, hm])))]
  | tLt _ _ | tEq _ _ => rfl

/-- **The renaming apart of a universal whose variables are below `k` is the one-to-one swap**
(`apartSwap`), as `Guarded.mapVars` renames. -/
theorem apart_eq_mapVars {g : Guarded Sig} {k : Nat} (hk : g.Below k) :
    g.apart k = g.mapVars (apartSwap g.xs k) id := by
  obtain ⟨hxs, hgs, hes⟩ := hk
  unfold Guarded.apart Guarded.mapVars
  dsimp only
  congr 1
  · exact List.map_congr_left fun x hx => by
      unfold apartSwap
      rw [ite_eq_left hx]
  · exact (List.map_id _).symm
  · exact List.map_congr_left fun q hq => by
      obtain ⟨G, i⟩ := q
      show (G.subst _, i) = (G.subst _, i)
      congr 1
      exact GActionPattern.subst_congr G fun m hm => by
        rw [apartSwap_eq (.inr (hgs _ hq m hm))]
  · exact List.map_congr_left fun e he => FormulaAtom.subst_apartName (hes e he)

/-- **The renaming apart of a universal whose variables are below `k` keeps the scope's reading of
its binders at argument-wise positions.** -/
theorem argwiseB_apart {g : Guarded Sig} {k : Nat} (hk : g.Below k) (arg : Sig.FunSym → Bool) :
    (g.apart k).argwiseB arg = g.argwiseB arg := by
  rw [apart_eq_mapVars hk]
  exact argwiseB_rename (apartSwap_injective hk.1) Function.injective_id g

/-- **The renaming apart of a universal whose variables are below `k` binds its binders as the
universal does**: it is what `guardedOf` reads of the universal renamed one to one
(`guardedOf_mapVars`). -/
theorem GuardedBinds.apart {φ : NNFFormula Sig} {g : Guarded Sig} (hg : guardedOf φ = some g)
    {k : Nat} (hk : g.Below k) : GuardedBinds (g.apart k) := by
  rw [apart_eq_mapVars hk]
  refine GuardedBinds.of_guardedOf (φ := φ.mapVars (apartSwap g.xs k) id) ?_
  rw [guardedOf_mapVars (apartSwap_injective hk.1) Function.injective_id, hg]
  rfl

/-! ## The binders renamed apart, and the leaf -/

/-- The renamed binders are at `k` and above. -/
theorem le_of_mem_apart_xs {g : Guarded Sig} {k : Nat} {y : TermMetaId}
    (h : y ∈ (g.apart k).xs) : k ≤ y.val := by
  simp only [Guarded.apart, List.mem_map] at h
  obtain ⟨x, -, rfl⟩ := h
  exact Nat.le_add_left k x.val

/-- **A variable below `k` is renamed to a binder of the renamed universal exactly where it is a
binder.** -/
theorem apartName_mem_apart_xs {g : Guarded Sig} {k : Nat} {m : TermMetaId} (hm : m.val < k) :
    Guarded.apartName g.xs k m ∈ (g.apart k).xs ↔ m ∈ g.xs := by
  constructor
  · intro h
    by_contra hmx
    rw [apartName_of_not_mem hmx] at h
    have := le_of_mem_apart_xs h
    omega
  · intro h
    rw [apartName_of_mem h]
    exact List.mem_map.mpr ⟨m, h, rfl⟩

/-- **No renamed binder is a variable of a positive atom of the leaf** (`BindersApart`), where
the leaf's variables are below `k`. -/
theorem bindersApart_apart {X : Ctx Sig} {g : Guarded Sig} {k : Nat}
    (hk : ∀ m ∈ X.flatMap Constraint.termMetas, m.val < k) :
    BindersApart (g.apart k).xs (readCtx X) := by
  intro a ha m hm hmx
  have h₁ := hk m (meta_mem_of_formula_mem_readCtx ha (by simpa [Constraint.termMetas] using hm))
  have h₂ := le_of_mem_apart_xs hmx
  omega

/-- **The variables of the renamed guards that are no renamed binder are the guards' variables
that are no binder**, where the guards' variables are below `k`. -/
theorem free_of_mem_apart {g : Guarded Sig} {k : Nat} (hk : g.Below k) {y : TermMetaId}
    (hy : y ∈ (g.apart k).guards.flatMap (fun (G, _) => G.metas) ++
      (g.apart k).eqs.flatMap (·.toTrace.termMetas))
    (hyx : y ∉ (g.apart k).xs) :
    y ∈ g.guards.flatMap (fun (G, _) => G.metas) ++ g.eqs.flatMap (·.toTrace.termMetas) ∧
      y ∉ g.xs := by
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨q, hq, hyq⟩ := List.mem_flatMap.mp hy
    obtain ⟨⟨G, i⟩, hp, rfl⟩ := List.mem_map.mp hq
    have hyp : y ∈ (G.subst fun m => .metaVar (Guarded.apartName g.xs k m)).metas := hyq
    rw [GActionPattern.metas_rename] at hyp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hyp
    have hmk := hk.2.1 _ hp m hm
    have hmx : m ∉ g.xs := fun h => hyx ((apartName_mem_apart_xs hmk).mpr h)
    rw [apartName_of_not_mem hmx]
    exact ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨(G, i), hp, hm⟩), hmx⟩
  · obtain ⟨e', he', hye⟩ := List.mem_flatMap.mp hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    rw [FormulaAtom.termMetas_rename] at hye
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hye
    have hmk := hk.2.2 e he m hm
    have hmx : m ∉ g.xs := fun h => hyx ((apartName_mem_apart_xs hmk).mpr h)
    rw [apartName_of_not_mem hmx]
    exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hm⟩), hmx⟩

/-- **A renamed equation guard has the guard's time points.** -/
theorem eqs_free_apart {φ : NNFFormula Sig} {g : Guarded Sig} (hg : guardedOf φ = some g)
    (k : Nat) : ∀ a ∈ (g.apart k).eqs, ∀ t ∈ (NNFFormula.atom false a).timeMetas,
      t ∈ (g.apart k).is ∨ t ∈ φ.freeTimeMetas := by
  intro a ha t ht
  simp only [Guarded.apart, List.mem_map] at ha
  obtain ⟨a₀, ha₀, rfl⟩ := ha
  refine SearchInstances.guardedOf_eqs_free hg a₀ ha₀ t ?_
  have he : (NNFFormula.atom false
      (a₀.subst (fun m => .metaVar (Guarded.apartName g.xs k m)) id)).timeMetas =
      (NNFFormula.atom false a₀).timeMetas := by
    cases a₀ <;> rfl
  rwa [he] at ht

/-! ## The values of the renamed binders -/

/-- **The binders' values under the new names**: the value of `x` at `x + k`. -/
@[expose] def apartVal (k : Nat) (v : TermMetaId → Sig.GTerm) : TermMetaId → Sig.GTerm :=
  fun y => v ⟨y.val - k⟩

/-- **The guards' valuation of the renamed universal at a renamed variable is the universal's at
the variable**, below `k`. -/
theorem guardVal_apartName (T : GTheory Sig) (g : Guarded Sig) {k : Nat} (tv : Sig.TermValuation)
    (v : TermMetaId → Sig.GTerm) {m : TermMetaId} (hm : m.val < k) :
    guardVal T (g.apart k).xs tv (apartVal k v) (Guarded.apartName g.xs k m) =
      guardVal T g.xs tv v m := by
  simp only [guardVal, overM]
  by_cases hmx : m ∈ g.xs
  · rw [ite_eq_left ((apartName_mem_apart_xs hm).mpr hmx), ite_eq_left hmx, apartName_of_mem hmx]
    simp [apartVal]
  · rw [ite_eq_right (by rwa [apartName_mem_apart_xs hm]), ite_eq_right hmx,
      apartName_of_not_mem hmx]

/-- **A renamed action has, under the renamed universal's guards' valuation, the action's value
under the universal's**, its variables below `k`. -/
theorem evalT_apart_act (T : GTheory Sig) (g : Guarded Sig) {k : Nat} (tv : Sig.TermValuation)
    (v : TermMetaId → Sig.GTerm) {G : GActionPattern Sig} (hG : ∀ m ∈ G.metas, m.val < k) :
    (G.subst fun m => .metaVar (Guarded.apartName g.xs k m)).evalT T
        (guardVal T (g.apart k).xs tv (apartVal k v)) =
      G.evalT T (guardVal T g.xs tv v) := by
  unfold GActionPattern.evalT
  rw [GActionPattern.eval_subst]
  congr 1
  exact GActionPattern.eval_congr G fun m hm => by
    rw [GTermPattern.eval_metaVar, guardVal_apartName T g tv v (hG m hm)]

/-- **A renamed atom holds under the renamed universal's guards' valuation where the atom holds
under the universal's**, its variables below `k`. -/
theorem evalT_apart_atom (T : GTheory Sig) (dt : GDetailedTrace Sig) (g : Guarded Sig) {k : Nat}
    (tv : Sig.TermValuation) (v : TermMetaId → Sig.GTerm) (iv : TimeValuation)
    {a : FormulaAtom Sig} (ha : ∀ m ∈ a.toTrace.termMetas, m.val < k) :
    (a.subst (fun m => .metaVar (Guarded.apartName g.xs k m)) id).evalT T dt
        (guardVal T (g.apart k).xs tv (apartVal k v)) iv ↔
      a.evalT T dt (guardVal T g.xs tv v) iv := by
  rw [FormulaAtom.evalT_subst]
  refine FormulaAtom.evalT_congr T dt a (fun m hm => ?_) (fun _ _ => rfl)
  rw [GTermPattern.eval_metaVar, guardVal_apartName T g tv v (ha m hm), normTerm_guardVal]

/-- **The guards of the renamed universal hold at the binders' values under the new names** where
the universal's guards hold, its variables below `k`. -/
theorem GuardsHoldAt.apart {T : GTheory Sig} {dt : GDetailedTrace Sig} {g : Guarded Sig}
    {k : Nat} (hk : g.Below k) {tv : Sig.TermValuation} {iv : TimeValuation}
    {v : TermMetaId → Sig.GTerm} {w : TimeMetaId → Nat} (h : GuardsHoldAt T dt g tv iv v w) :
    GuardsHoldAt T dt (g.apart k) tv iv (apartVal k v) w := by
  refine ⟨fun p hp => ?_, fun a ha => ?_⟩
  · obtain ⟨⟨G, i⟩, hq, rfl⟩ := List.mem_map.mp hp
    exact (evalT_apart_atom T dt g tv v _ (a := .action G i) fun m hm =>
      hk.2.1 _ hq m (by simpa [FormulaAtom.toTrace, TraceFormula.termMetas] using hm)).mpr
      (h.1 _ hq)
  · simp only [Guarded.apart, List.mem_map] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    exact (evalT_apart_atom T dt g tv v _ fun m hm => hk.2.2 a₀ ha₀ m hm).mpr (h.2 a₀ ha₀)

/-- **The leaf observes the renamed guards' actions at the binders' values under the new names**
where it observes the guards' actions, the universal's variables below `k`. -/
theorem GuardsObservedAt.apart {T : GTheory Sig} {own : Ctx Sig} {g : Guarded Sig} {k : Nat}
    (hk : g.Below k) {tv : Sig.TermValuation} {iv : TimeValuation} {v : TermMetaId → Sig.GTerm}
    {w : TimeMetaId → Nat} {slot : TimeMetaId → TimeMetaId}
    (h : GuardsObservedAt T own g tv iv v w slot) :
    GuardsObservedAt T own (g.apart k) tv iv (apartVal k v) w slot := by
  intro p hp
  obtain ⟨⟨G, i⟩, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hiv, A, hA, hAv⟩ := h _ hq
  exact ⟨hiv, A, hA, by rw [hAv]; exact (evalT_apart_act T g tv v (hk.2.1 _ hq)).symm⟩

/-! ## The bindings read back -/

/-- **The bindings read back bind a binder to what the match binds its new name to.** -/
theorem lookup_bindingsBack {k : Nat} {xs : List TermMetaId} (hxs : ∀ y ∈ xs, k ≤ y.val)
    {x : TermMetaId} (hx : (⟨x.val + k⟩ : TermMetaId) ∈ xs) (σ : Bindings Sig) :
    (bindingsBack true k xs σ).lookup x = σ.lookup ⟨x.val + k⟩ := by
  obtain ⟨xv⟩ := x
  have hb : bindingsBack true k xs σ =
      (σ.filter fun b => xs.contains b.1).map fun b => (⟨b.1.val - k⟩, b.2) := rfl
  rw [hb]
  clear hb
  induction σ with
  | nil => rfl
  | cons b σ ih =>
      obtain ⟨⟨yv⟩, p⟩ := b
      by_cases hy : xs.contains ⟨yv⟩ = true
      · have hyk : k ≤ yv := hxs _ (List.contains_iff_mem.mp hy)
        simp only [List.filter_cons, hy, ↓reduceIte, List.map_cons, Bindings.lookup_cons, ih]
        by_cases hyx : yv = xv + k
        · subst hyx
          simp
        · have h1 : (⟨yv - k⟩ : TermMetaId) ≠ ⟨xv⟩ := by
            simp only [ne_eq, TermMetaId.mk.injEq]; omega
          have h2 : (⟨yv⟩ : TermMetaId) ≠ ⟨xv + k⟩ := by
            simp only [ne_eq, TermMetaId.mk.injEq]; omega
          simp only [h1, h2, ↓reduceIte]
      · have h2 : (⟨yv⟩ : TermMetaId) ≠ ⟨xv + k⟩ := fun h =>
          hy (h ▸ List.contains_iff_mem.mpr hx)
        simp only [List.filter_cons, hy, Bool.false_eq_true, ↓reduceIte, Bindings.lookup_cons,
          h2, ih]

end Tamalean.Metatheory.Refutation.SolvedForm
