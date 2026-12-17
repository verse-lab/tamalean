module

public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Subperm
public import Tamalean.Engine.Proof.Constraints.OpenEquality

/-!
# The definitions of a context have no cycle, and their substitution ends

A context's definitions (`ctxDefs`) are read from its equations, each accepted only where its
metavariable is not already defined and does not occur in what its right-hand side resolves to
(`addDef`).  So they have no cycle (`ctxDefs_acyclic`): no metavariable is reached from itself
through definitions that mention one another.  A chain of definitions without a cycle mentions
each defined metavariable once, so it is no longer than the definitions; substituting them as
often as there are definitions reaches a pattern they leave alone, and `resolveN` stops there
(`resolveN_fixed`).  So resolving a resolved pattern changes nothing (`resolveN_resolveN`): the
checker's reductions that read a context after its definitions accept what the search proposes
under the resolved pattern.  And substituting definitions keeps a constant and the head of an
application (`resolveN_fresh`, `resolveN_const`, `resolveN_func`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker


variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Metavariables under a substitution -/

/-- A metavariable of a substituted pattern comes from the substitute of one of its own. -/
theorem exists_of_mem_metas_subst (σ : TermMetaId → Sig.GTermPattern) {x : TermMetaId} :
    ∀ p : Sig.GTermPattern, x ∈ (p.subst σ).metas → ∃ m ∈ p.metas, x ∈ (σ m).metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro h; exact ⟨id, by simp, h⟩
  | fresh _ | const _ => intro h; simp at h
  | func f args ih =>
      intro h
      simp only [GTermPattern.subst_func, GTermPattern.metas_func, List.mem_flatMap,
        List.mem_map] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, hx⟩ := h
      obtain ⟨m, hm, hxm⟩ := ih a ha hx
      exact ⟨m, by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩, hxm⟩

/-- The substitute of a metavariable of a pattern is in the substituted pattern. -/
theorem mem_metas_subst_of_mem (σ : TermMetaId → Sig.GTermPattern) {m x : TermMetaId} :
    ∀ p : Sig.GTermPattern, m ∈ p.metas → x ∈ (σ m).metas → x ∈ (p.subst σ).metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      intro hm hx
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm
      exact hx
  | fresh _ | const _ => intro hm; simp at hm
  | func f args ih =>
      intro hm hx
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨a, ha, hma⟩ := hm
      simp only [GTermPattern.subst_func, GTermPattern.metas_func, List.mem_flatMap, List.mem_map]
      exact ⟨_, ⟨a, ha, rfl⟩, ih a ha hma hx⟩

/-- A substitution that leaves every metavariable of a pattern alone leaves the pattern alone. -/
theorem subst_eq_self {σ : TermMetaId → Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, (∀ m ∈ p.metas, σ m = .metaVar m) → p.subst σ = p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro h; exact h id (by simp)
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro h
      simp only [GTermPattern.subst_func, GTerm.func.injEq, true_and]
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun a ha => ih a ha fun m hm =>
        h m (by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩)

/-- A list a function maps to itself has each of its members fixed by it. -/
theorem eq_of_map_eq_self {α : Type} {g : α → α} :
    ∀ {cs : List α}, cs.map g = cs → ∀ c ∈ cs, g c = c
  | [], _, c, hc => absurd hc List.not_mem_nil
  | a :: cs, h, c, hc => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact eq_of_map_eq_self h.2 c hc

/-- A substitution that leaves a pattern alone leaves each of its metavariables alone. -/
theorem subst_eq_self_metaVar {σ : TermMetaId → Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, p.subst σ = p → ∀ m ∈ p.metas, σ m = .metaVar m := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      intro h m hm
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm
      simpa only [GTermPattern.subst_metaVar] using h
  | fresh _ | const _ => intro _ m hm; simp at hm
  | func f args ih =>
      intro h m hm
      simp only [GTermPattern.subst_func, GTerm.func.injEq, true_and] at h
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨a, ha, hma⟩ := hm
      exact ih a ha (eq_of_map_eq_self h a ha) m hma

/-- A substitution of definitions leaves a fresh name alone. -/
theorem resolveN_fresh (defs : List (TermMetaId × Sig.GTermPattern)) (k : Nat) :
    ∀ n, resolveN defs n (.fresh k) = .fresh k
  | 0 => rfl
  | n + 1 => by simp [resolveN]

/-- A substitution of definitions leaves a public name alone. -/
theorem resolveN_const (defs : List (TermMetaId × Sig.GTermPattern)) (c : String) :
    ∀ n, resolveN defs n (.const c) = .const c
  | 0 => rfl
  | n + 1 => by simp [resolveN]

/-- A substitution of definitions keeps the head of an application, and its arity. -/
theorem resolveN_func (defs : List (TermMetaId × Sig.GTermPattern)) (f : Sig.FunSym) :
    ∀ n (as : List Sig.GTermPattern), ∃ bs, resolveN defs n (.func f as) = .func f bs ∧
      bs.length = as.length
  | 0, as => ⟨as, rfl, rfl⟩
  | n + 1, as => by
      simp only [resolveN, GTermPattern.subst_func]
      split
      · exact ⟨as, rfl, rfl⟩
      · obtain ⟨bs, h, hl⟩ := resolveN_func defs f n (as.map (GTerm.subst (defsSubst defs)))
        exact ⟨bs, h, by simp [hl]⟩

/-! ## The relation of definitions -/

/-- **One definition leads to a metavariable**: `x` is defined, and its definition mentions
`y`. -/
@[expose] def DefStep (defs : List (TermMetaId × Sig.GTermPattern)) (x y : TermMetaId) : Prop :=
  hasDef defs x = true ∧ y ∈ (defsSubst defs x).metas

/-- **The definitions have no cycle**: no metavariable is reached from itself through them. -/
@[expose] def DefsAcyclic (defs : List (TermMetaId × Sig.GTermPattern)) : Prop :=
  ∀ x, ¬ Relation.TransGen (DefStep defs) x x

/-- An undefined metavariable is its own substitute. -/
theorem defsSubst_of_hasDef_eq_false {defs : List (TermMetaId × Sig.GTermPattern)}
    {x : TermMetaId} (h : hasDef defs x = false) : defsSubst defs x = .metaVar x := by
  unfold hasDef at h
  unfold defsSubst
  rw [List.find?_eq_none.mpr fun d hd => by
    have := List.any_eq_false.mp h d hd
    simpa using this]

/-- A path through the definitions: each metavariable defined, and its definition mentioning the
next. -/
def DefPath (defs : List (TermMetaId × Sig.GTermPattern)) : List TermMetaId → Prop
  | [] => True
  | [x] => hasDef defs x = true
  | x :: y :: rest => DefStep defs x y ∧ DefPath defs (y :: rest)

/-- Every metavariable of a path is defined. -/
theorem DefPath.hasDef_of_mem {defs : List (TermMetaId × Sig.GTermPattern)} :
    ∀ {xs : List TermMetaId}, DefPath defs xs → ∀ x ∈ xs, hasDef defs x = true
  | [], _, _, hx => by cases hx
  | [y], h, x, hx => by rw [List.mem_singleton.mp hx]; exact h
  | y :: z :: rest, h, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1.1
      · exact DefPath.hasDef_of_mem h.2 x hx

/-- A path leads from its first metavariable to every later one. -/
theorem DefPath.transGen_of_mem {defs : List (TermMetaId × Sig.GTermPattern)} :
    ∀ {x : TermMetaId} {rest : List TermMetaId}, DefPath defs (x :: rest) →
      ∀ b ∈ rest, Relation.TransGen (DefStep defs) x b
  | _, [], _, _, hb => by cases hb
  | x, y :: rest, h, b, hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact .single h.1
      · exact .head h.1 (DefPath.transGen_of_mem h.2 b hb)

/-- A path leads from a metavariable to every one after it. -/
theorem DefPath.transGen {defs : List (TermMetaId × Sig.GTermPattern)} :
    ∀ {xs : List TermMetaId}, DefPath defs xs → ∀ {a b : TermMetaId}, [a, b].Sublist xs →
      Relation.TransGen (DefStep defs) a b
  | [], _, _, _, h => by simp at h
  | [x], _, a, b, h => by
      have := h.length_le
      simp at this
  | x :: y :: rest, h, a, b, hs => by
      rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, hs⟩
      · exact DefPath.transGen h.2 hs
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
        exact DefPath.transGen_of_mem h b (hs.subset (List.mem_singleton_self b))

/-- **A path through definitions without a cycle is no longer than the definitions**: it mentions
each defined metavariable once. -/
theorem DefPath.length_le {defs : List (TermMetaId × Sig.GTermPattern)} (hac : DefsAcyclic defs)
    {xs : List TermMetaId} (h : DefPath defs xs) : xs.length ≤ defs.length := by
  have hnd : xs.Nodup := List.nodup_iff_sublist.mpr fun a ha => hac a (h.transGen ha)
  have hsub : xs ⊆ defs.map Prod.fst := fun x hx => by
    have := h.hasDef_of_mem x hx
    unfold hasDef at this
    obtain ⟨d, hd, hdx⟩ := List.any_eq_true.mp this
    exact List.mem_map.mpr ⟨d, hd, by simpa using hdx⟩
  simpa using (hnd.subperm hsub).length_le

/-! ## Substituting the definitions again and again -/

/-- The substitution `σ`, applied `k` times. -/
@[expose] def substIter (σ : TermMetaId → Sig.GTermPattern) : Nat → Sig.GTermPattern → Sig.GTermPattern
  | 0, p => p
  | k + 1, p => substIter σ k (p.subst σ)

/-- The last application of the substitution can be taken last. -/
theorem substIter_succ' (σ : TermMetaId → Sig.GTermPattern) :
    ∀ (k : Nat) (p : Sig.GTermPattern), substIter σ (k + 1) p = (substIter σ k p).subst σ
  | 0, _ => rfl
  | k + 1, p => substIter_succ' σ k (p.subst σ)

/-- A pattern the substitution leaves alone stays as it is. -/
theorem substIter_of_fixed {σ : TermMetaId → Sig.GTermPattern} {p : Sig.GTermPattern}
    {j : Nat} (h : (substIter σ j p).subst σ = substIter σ j p) :
    ∀ k, j ≤ k → substIter σ k p = substIter σ j p := by
  intro k hk
  induction k with
  | zero => rw [Nat.le_zero.mp hk]
  | succ k ih =>
      rcases Nat.lt_or_eq_of_le hk with hk | hk
      · rw [substIter_succ', ih (Nat.lt_succ_iff.mp hk), h]
      · rw [hk]

/-- **`resolveN` is the substitution applied some number of times**, stopping where it changes
nothing, or where its fuel ends. -/
theorem resolveN_eq_substIter (defs : List (TermMetaId × Sig.GTermPattern)) :
    ∀ (n : Nat) (p : Sig.GTermPattern), ∃ j ≤ n,
      resolveN defs n p = substIter (defsSubst defs) j p ∧
      (j < n → (substIter (defsSubst defs) j p).subst (defsSubst defs) =
        substIter (defsSubst defs) j p)
  | 0, p => ⟨0, Nat.le_refl 0, rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | n + 1, p => by
      simp only [resolveN]
      split
      · rename_i h
        exact ⟨0, Nat.zero_le _, rfl, fun _ => h⟩
      · obtain ⟨j, hj, he, hf⟩ := resolveN_eq_substIter defs n (p.subst (defsSubst defs))
        exact ⟨j + 1, Nat.succ_le_succ hj, he, fun h => hf (Nat.lt_of_succ_lt_succ h)⟩

/-- **A defined metavariable `k` substitutions away is the end of a path of `k + 1`
definitions**, from a metavariable of the pattern. -/
theorem exists_defPath {defs : List (TermMetaId × Sig.GTermPattern)} :
    ∀ (k : Nat) (p : Sig.GTermPattern) {y : TermMetaId},
      y ∈ (substIter (defsSubst defs) k p).metas → hasDef defs y = true →
      ∃ xs : List TermMetaId, xs.length = k + 1 ∧ DefPath defs xs ∧
        ∃ x₀, xs.head? = some x₀ ∧ x₀ ∈ p.metas
  | 0, p, y, hy, hd => ⟨[y], rfl, hd, y, rfl, hy⟩
  | k + 1, p, y, hy, hd => by
      obtain ⟨xs, hl, hp, z, hz, hzp⟩ := exists_defPath k (p.subst (defsSubst defs)) hy hd
      obtain ⟨x, hx, hzx⟩ := exists_of_mem_metas_subst (defsSubst defs) p hzp
      have hzd : hasDef defs z = true := hp.hasDef_of_mem z (List.mem_of_head? hz)
      have hxd : hasDef defs x = true := by
        cases hxd : hasDef defs x
        · rw [defsSubst_of_hasDef_eq_false hxd] at hzx
          simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hzx
          rw [hzx] at hzd
          rw [hzd] at hxd
          cases hxd
        · rfl
      refine ⟨x :: xs, by simp [hl], ?_, x, rfl, hx⟩
      cases xs with
      | nil => cases hz
      | cons z' rest =>
          simp only [List.head?_cons, Option.some.injEq] at hz
          subst hz
          exact ⟨⟨hxd, hzx⟩, hp⟩

/-- **Without a cycle, substituting the definitions as often as there are definitions reaches a
pattern they leave alone.** -/
theorem substIter_fixed {defs : List (TermMetaId × Sig.GTermPattern)} (hac : DefsAcyclic defs)
    (p : Sig.GTermPattern) :
    (substIter (defsSubst defs) defs.length p).subst (defsSubst defs) =
      substIter (defsSubst defs) defs.length p := by
  refine subst_eq_self _ fun m hm => ?_
  cases hd : hasDef defs m
  · exact defsSubst_of_hasDef_eq_false hd
  · obtain ⟨xs, hl, hp, -⟩ := exists_defPath defs.length p hm hd
    have := hp.length_le hac
    omega

/-- **Resolution ends at a pattern the definitions leave alone**, and every further substitution
leaves it so. -/
theorem resolveN_eq_substIter_fixed {defs : List (TermMetaId × Sig.GTermPattern)}
    (hac : DefsAcyclic defs) (p : Sig.GTermPattern) :
    ∃ j, resolveN defs (defs.length + 1) p = substIter (defsSubst defs) j p ∧
      ∀ k, j ≤ k → substIter (defsSubst defs) k p = substIter (defsSubst defs) j p := by
  obtain ⟨j, hj, he, hf⟩ := resolveN_eq_substIter defs (defs.length + 1) p
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · exact ⟨j, he, substIter_of_fixed (hf hj)⟩
  · have hL := substIter_of_fixed (substIter_fixed hac p)
    refine ⟨defs.length + 1, he, fun k hk => ?_⟩
    rw [hL k (by omega), hL (defs.length + 1) (by omega)]

/-- **What the definitions resolve a pattern to, they leave alone.** -/
theorem resolveN_fixed {defs : List (TermMetaId × Sig.GTermPattern)} (hac : DefsAcyclic defs)
    (p : Sig.GTermPattern) :
    (resolveN defs (defs.length + 1) p).subst (defsSubst defs) =
      resolveN defs (defs.length + 1) p := by
  obtain ⟨j, he, hk⟩ := resolveN_eq_substIter_fixed hac p
  rw [he, ← substIter_succ', hk (j + 1) (Nat.le_succ j)]

/-- A pattern the definitions leave alone resolves to itself. -/
theorem resolveN_of_fixed {defs : List (TermMetaId × Sig.GTermPattern)} {q : Sig.GTermPattern}
    (h : q.subst (defsSubst defs) = q) : ∀ n, resolveN defs n q = q
  | 0 => rfl
  | n + 1 => by simp [resolveN, h]

/-- **Resolving a resolved pattern changes nothing.** -/
theorem resolveN_resolveN {defs : List (TermMetaId × Sig.GTermPattern)} (hac : DefsAcyclic defs)
    (p : Sig.GTermPattern) :
    resolveN defs (defs.length + 1) (resolveN defs (defs.length + 1) p) =
      resolveN defs (defs.length + 1) p :=
  resolveN_of_fixed (resolveN_fixed hac p) _

/-! ## The definitions of a context have no cycle -/

/-- An undefined metavariable that a metavariable of a pattern leads to through the definitions
is in what they resolve the pattern to: substituting them never removes it. -/
theorem mem_metas_resolveN_of_reach {defs : List (TermMetaId × Sig.GTermPattern)}
    (hac : DefsAcyclic defs) {m : TermMetaId} (hm : hasDef defs m = false)
    {t : Sig.GTermPattern} {y : TermMetaId} (hy : y ∈ t.metas)
    (h : Relation.ReflTransGen (DefStep defs) y m) :
    m ∈ (resolveN defs (defs.length + 1) t).metas := by
  -- the path is followed by the substitutions
  have reach : ∀ {z}, Relation.ReflTransGen (DefStep defs) y z →
      ∃ ℓ, z ∈ (substIter (defsSubst defs) ℓ t).metas := by
    intro z hz
    induction hz with
    | refl => exact ⟨0, hy⟩
    | tail _ hwz ih =>
        obtain ⟨ℓ, hℓ⟩ := ih
        exact ⟨ℓ + 1, by
          rw [substIter_succ']
          exact mem_metas_subst_of_mem _ _ hℓ hwz.2⟩
  -- an undefined metavariable stays
  have stays : ∀ k, m ∈ (substIter (defsSubst defs) k t).metas →
      ∀ k', k ≤ k' → m ∈ (substIter (defsSubst defs) k' t).metas := by
    intro k hk k' hk'
    induction k' with
    | zero => rwa [Nat.le_zero.mp hk'] at hk
    | succ k' ih =>
        rcases Nat.lt_or_eq_of_le hk' with hk' | hk'
        · rw [substIter_succ']
          refine mem_metas_subst_of_mem _ _ (ih (Nat.lt_succ_iff.mp hk')) ?_
          rw [defsSubst_of_hasDef_eq_false hm]
          simp
        · rwa [← hk']
  obtain ⟨ℓ, hℓ⟩ := reach h
  obtain ⟨j, he, hk⟩ := resolveN_eq_substIter_fixed hac t
  rw [he, ← hk (max ℓ j) (Nat.le_max_right _ _)]
  exact stays ℓ hℓ _ (Nat.le_max_left _ _)

/-- Whether a metavariable is defined, with one definition more in front. -/
theorem hasDef_cons (d : TermMetaId × Sig.GTermPattern)
    (defs : List (TermMetaId × Sig.GTermPattern)) (x : TermMetaId) :
    hasDef (d :: defs) x = (d.1 == x || hasDef defs x) := by
  simp [hasDef]

/-- The substitute of a metavariable, with one definition more in front. -/
theorem defsSubst_cons (d : TermMetaId × Sig.GTermPattern)
    (defs : List (TermMetaId × Sig.GTermPattern)) (x : TermMetaId) :
    defsSubst (d :: defs) x = if d.1 = x then d.2 else defsSubst defs x := by
  unfold defsSubst
  by_cases h : d.1 = x <;> simp [h]

/-- One step of the definitions with one more in front: from its metavariable, or an old one. -/
theorem defStep_cons {d : TermMetaId × Sig.GTermPattern}
    {defs : List (TermMetaId × Sig.GTermPattern)} {x y : TermMetaId} :
    DefStep (d :: defs) x y → (x = d.1 ∧ y ∈ d.2.metas) ∨ (x ≠ d.1 ∧ DefStep defs x y) := by
  intro ⟨hd, hy⟩
  rw [defsSubst_cons] at hy
  by_cases h : d.1 = x
  · simp only [h, ↓reduceIte] at hy
    exact .inl ⟨h.symm, hy⟩
  · simp only [h, ↓reduceIte] at hy
    rw [hasDef_cons] at hd
    simp only [Bool.or_eq_true, beq_iff_eq, h, false_or] at hd
    exact .inr ⟨Ne.symm h, hd, hy⟩

/-- A path through the definitions with one more in front either keeps to the old ones, or
reaches the new one's metavariable through the old ones and goes on from there. -/
theorem reach_cons {d : TermMetaId × Sig.GTermPattern}
    {defs : List (TermMetaId × Sig.GTermPattern)} {x y : TermMetaId}
    (h : Relation.ReflTransGen (DefStep (d :: defs)) x y) :
    Relation.ReflTransGen (DefStep defs) x y ∨
      (Relation.ReflTransGen (DefStep defs) x d.1 ∧
        Relation.ReflTransGen (DefStep (d :: defs)) d.1 y) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl .refl
  | head hxz hzy ih =>
      rcases defStep_cons hxz with ⟨rfl, -⟩ | ⟨-, hxz'⟩
      · exact .inr ⟨.refl, .head hxz hzy⟩
      · rcases ih with ih | ⟨ih₁, ih₂⟩
        · exact .inl (.head hxz' ih)
        · exact .inr ⟨.head hxz' ih₁, ih₂⟩

/-- **A definition whose metavariable is undefined and not in what its right-hand side resolves
to adds no cycle.** -/
theorem acyclic_cons {d : TermMetaId × Sig.GTermPattern}
    {defs : List (TermMetaId × Sig.GTermPattern)} (hac : DefsAcyclic defs)
    (hnd : hasDef defs d.1 = false)
    (hocc : d.1 ∉ (resolveN defs (defs.length + 1) d.2).metas) : DefsAcyclic (d :: defs) := by
  -- a metavariable of the right-hand side leads back to the new metavariable only through it
  have back : ∀ c, c ∈ d.2.metas → ¬ Relation.ReflTransGen (DefStep defs) c d.1 :=
    fun c hc hcm => hocc (mem_metas_resolveN_of_reach hac hnd hc hcm)
  intro a ha
  obtain ⟨b, hab, hba⟩ := Relation.TransGen.head'_iff.mp ha
  rcases defStep_cons hab with ⟨rfl, hb⟩ | ⟨hne, hab'⟩
  · rcases reach_cons hba with h | ⟨h, -⟩
    · exact back b hb h
    · exact back b hb h
  · rcases reach_cons hba with h | ⟨h, hma⟩
    · exact hac a (Relation.TransGen.head' hab' h)
    · rcases Relation.ReflTransGen.cases_head hma with hma | ⟨c, hmc, hca⟩
      · exact hne hma.symm
      · rcases defStep_cons hmc with ⟨-, hc⟩ | ⟨hmm, -⟩
        · rcases reach_cons hca with h' | ⟨h', -⟩
          · exact back c hc (h'.trans (Relation.ReflTransGen.head hab' h))
          · exact back c hc h'
        · exact hmm rfl

variable {sorted : List TermMetaId}

/-- **Accepting an equation as a definition adds no cycle** (`addDef`): its metavariable is
undefined, and not in what the right-hand side resolves to. -/
theorem addDef_acyclic {defs : List (TermMetaId × Sig.GTermPattern)} (hac : DefsAcyclic defs)
    (e : Sig.GTermPattern × Sig.GTermPattern) : DefsAcyclic (addDef sorted defs e) := by
  unfold addDef
  split
  · exact hac
  · rename_i d _
    split
    · exact hac
    · rename_i h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
      exact acyclic_cons hac h.1 fun hm => by simp [hm] at h

/-- **The definitions of a context have no cycle.** -/
theorem ctxDefs_acyclic (T : GTheory Sig) (ctx : Ctx Sig) : DefsAcyclic (ctxDefs T ctx) := by
  have h : ∀ (l : List (Sig.GTermPattern × Sig.GTermPattern)) defs, DefsAcyclic defs →
      DefsAcyclic (l.foldl (addDef (sortedMetas ctx)) defs) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons e l ih => exact fun defs h => ih _ (addDef_acyclic h e)
  rw [ctxDefs_eq_foldl]
  refine h _ [] fun x hx => ?_
  obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp hx
  simp [DefStep, hasDef] at hb

/-- **Resolving a pattern a context's definitions resolved changes nothing.** -/
theorem resolveN_ctxDefs_resolveN (T : GTheory Sig) (ctx : Ctx Sig) (p : Sig.GTermPattern) :
    resolveN (ctxDefs T ctx) ((ctxDefs T ctx).length + 1)
        (resolveN (ctxDefs T ctx) ((ctxDefs T ctx).length + 1) p) =
      resolveN (ctxDefs T ctx) ((ctxDefs T ctx).length + 1) p :=
  resolveN_resolveN (ctxDefs_acyclic T ctx) p

end Tamalean.Metatheory.Refutation.Checker
