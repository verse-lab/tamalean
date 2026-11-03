module

public import Tamalean.Engine.Search.MatchModulo
public import Tamalean.Engine.Search.RefutationSearch
public import Tamalean.Engine.Normalized.DestructorFree
import Tamalean.Engine.Proof.Matching.MatchSound
import Tamalean.Core.Search.Resolution

/-!
# Matching modulo AC finds the matchers at the seed's guards

Under a carrier that is not constructor-structural the saturation also matches a guard modulo the
theory (`matchActModE`, `matchEqGuard`): it normalizes the guard's instance and the observation,
and matches the first against the second modulo AC (`matchModAC`), congruently at every symbol but
the theory's AC ones.  Where the seed's guards bind their variables at argument-wise positions only,
no variable of a guard occurs below an AC symbol (`varsCongruent`).  This file proves that the
matcher then finds the matcher that maps each variable to what the subject has at its position:

* **`matchModAC_complete`**: a pattern whose variables occur below no AC symbol, and whose AC
  applications have two arguments (`acBinary`), matches its instance at any values of its variables
  (`instVars`), extending the bindings with exactly those values (`ExtendsAt`).  A pattern without
  the variables matches itself (`mem_matchModAC_self`), its AC applications element by element.
* **`matchActModE_complete`**: so does a guard against an observation in normal form, where the
  observation's normal form is the instance of the guard's at its unbound variables.  The two are
  normalized at one offset (`normPatAt`), at which two terms equal modulo the theory have one
  normal form (`normPatAt_eq_of_openEq`, with the other facts about that offset).
* **`matchEqGuard_complete`**: the same at an equation guard, up to a syntactic matcher that is the
  same modulo the theory (`sameBindingsModE`), which the matcher takes instead.
* **`findGuardMatch_eq_none_of_modRun`**: where the guards' matcher finds no instance, it finds
  none at the end of any of its runs (`ModRun`), each guard matched syntactically or modulo the
  theory.
* **`mem_matchActModE_uncapped`, `mem_matchEqGuards_mono`**: the matcher capped at `dealCap`
  finds no matcher the uncapped one, in the search's last tier, misses, and the equation guards'
  matcher modulo the theory none the syntactic one finds (`MatchesMore`); so where the guards
  match with the cap, they match without it (`findGuardMatch_isSome_of_mono`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The patterns the matcher reads congruently -/

/-- **The variables `vars` replaced by their values `τ`**, every other metavariable kept. -/
@[expose] def instVars (vars : List TermMetaId) (τ : TermMetaId → Sig.GTermPattern) :
    TermMetaId → Sig.GTermPattern :=
  fun v => if vars.contains v then τ v else .metaVar v

mutual

/-- **Every application of a symbol of `acs` has two arguments.** -/
@[expose] def acBinary (acs : List Sig.FunSym) : Sig.GTermPattern → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f ps => (!acs.contains f || ps.length == 2) && acBinaryList acs ps

/-- `acBinary` of every pattern of the list. -/
@[expose] def acBinaryList (acs : List Sig.FunSym) : List Sig.GTermPattern → Bool
  | [] => true
  | p :: ps => acBinary acs p && acBinaryList acs ps

end

mutual

/-- **No variable of `vars` occurs below a symbol of `acs`**: the matcher modulo AC reads the
positions of the variables congruently. -/
@[expose] def varsCongruent (acs : List Sig.FunSym) (vars : List TermMetaId) :
    Sig.GTermPattern → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f ps =>
      if acs.contains f then (GTermPattern.func f ps).metas.all fun v => !vars.contains v
      else varsCongruentList acs vars ps

/-- `varsCongruent` of every pattern of the list. -/
@[expose] def varsCongruentList (acs : List Sig.FunSym) (vars : List TermMetaId) :
    List Sig.GTermPattern → Bool
  | [] => true
  | p :: ps => varsCongruent acs vars p && varsCongruentList acs vars ps

end

@[simp] theorem acBinaryList_eq (acs : List Sig.FunSym) (ps : List Sig.GTermPattern) :
    acBinaryList acs ps = ps.all (acBinary acs) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [acBinaryList, ih]

@[simp] theorem varsCongruentList_eq (acs : List Sig.FunSym) (vars : List TermMetaId)
    (ps : List Sig.GTermPattern) : varsCongruentList acs vars ps = ps.all (varsCongruent acs vars) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [varsCongruentList, ih]

@[simp] theorem patSizeList_eq (ps : List Sig.GTermPattern) :
    patSizeList ps = (ps.map patSize).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [patSizeList, ih]

theorem patSize_func (f : Sig.FunSym) (ps : List Sig.GTermPattern) :
    patSize (.func f ps) = (ps.map patSize).sum + 1 := by
  simp [patSize]

theorem le_sum_of_mem_nat {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons b l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega

theorem patSize_le_of_mem {f : Sig.FunSym} {ps : List Sig.GTermPattern} {p : Sig.GTermPattern}
    (h : p ∈ ps) : patSize p + 1 ≤ patSize (.func f ps) := by
  rw [patSize_func]
  have := le_sum_of_mem_nat (List.mem_map_of_mem (f := patSize) h)
  omega

theorem one_le_patSize (p : Sig.GTermPattern) : 1 ≤ patSize p := by
  cases p <;> simp [patSize]

/-! ## The elements of an AC spine -/

/-- **An element of the `f`-spine of a pattern** is a part of it, no larger, with no more
metavariables, binary at the AC symbols where the pattern is. -/
theorem mem_acElemsN {acs : List Sig.FunSym} {f : Sig.FunSym} :
    ∀ (k : Nat) (p q : Sig.GTermPattern), q ∈ acElemsN f k p →
      patSize q ≤ patSize p ∧ (∀ v ∈ q.metas, v ∈ p.metas) ∧
        (acBinary acs p = true → acBinary acs q = true)
  | 0, p, q, h => by
      simp only [acElemsN, List.mem_singleton] at h
      subst h
      exact ⟨Nat.le_refl _, fun _ h => h, id⟩
  | k + 1, p, q, h => by
      match p, h with
      | .func g [a, b], h =>
          simp only [acElemsN] at h
          split at h
          · rcases List.mem_append.mp h with h | h
            · obtain ⟨h1, h2, h3⟩ := mem_acElemsN (acs := acs) k a q h
              refine ⟨Nat.le_trans h1 (Nat.le_of_lt (Nat.lt_of_succ_le
                (patSize_le_of_mem (f := g) (by simp)))), fun v hv => ?_, fun hb => h3 ?_⟩
              · simp only [GTermPattern.metas_func, List.mem_flatMap]
                exact ⟨a, by simp, h2 v hv⟩
              · simp only [acBinary, acBinaryList_eq, List.all_cons, List.all_nil,
                  Bool.and_true, Bool.and_eq_true] at hb
                exact hb.2.1
            · obtain ⟨h1, h2, h3⟩ := mem_acElemsN (acs := acs) k b q h
              refine ⟨Nat.le_trans h1 (Nat.le_of_lt (Nat.lt_of_succ_le
                (patSize_le_of_mem (f := g) (by simp)))), fun v hv => ?_, fun hb => h3 ?_⟩
              · simp only [GTermPattern.metas_func, List.mem_flatMap]
                exact ⟨b, by simp, h2 v hv⟩
              · simp only [acBinary, acBinaryList_eq, List.all_cons, List.all_nil,
                  Bool.and_true, Bool.and_eq_true] at hb
                exact hb.2.2
          · simp only [List.mem_singleton] at h
            subst h
            exact ⟨Nat.le_refl _, fun _ h => h, id⟩
      | .metaVar _, h | .fresh _, h | .const _, h =>
          simp only [acElemsN, List.mem_singleton] at h
          subst h
          exact ⟨Nat.le_refl _, fun _ h => h, id⟩
      | .func g [], h | .func g [_], h | .func g (_ :: _ :: _ :: _), h =>
          simp only [acElemsN, List.mem_singleton] at h
          subst h
          exact ⟨Nat.le_refl _, fun _ h => h, id⟩

/-- **An element of the spine of a binary application of `f` is smaller than it.** -/
theorem patSize_lt_of_mem_acElems {acs : List Sig.FunSym} {f : Sig.FunSym} {a b q : Sig.GTermPattern}
    (h : q ∈ acElems f (.func f [a, b])) :
    patSize q < patSize (.func f [a, b]) ∧ (∀ v ∈ q.metas, v ∈ (GTermPattern.func f [a, b]).metas) ∧
      (acBinary acs (.func f [a, b]) = true → acBinary acs q = true) := by
  have hsz : patSize (GTermPattern.func f [a, b]) = patSize a + patSize b + 1 := by
    simp [patSize_func]
  unfold acElems at h
  rw [hsz] at h
  simp only [acElemsN, ite_true] at h
  have hb' : acBinary acs (.func f [a, b]) = true → acBinary acs a = true ∧ acBinary acs b = true :=
    fun hb => by
      simp only [acBinary, acBinaryList_eq, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at hb
      exact hb.2
  rcases List.mem_append.mp h with h | h
  · obtain ⟨h1, h2, h3⟩ := mem_acElemsN (acs := acs) _ a q h
    refine ⟨by rw [hsz]; omega, fun v hv => ?_, fun hb => h3 (hb' hb).1⟩
    simp only [GTermPattern.metas_func, List.mem_flatMap]
    exact ⟨a, by simp, h2 v hv⟩
  · obtain ⟨h1, h2, h3⟩ := mem_acElemsN (acs := acs) _ b q h
    refine ⟨by rw [hsz]; omega, fun v hv => ?_, fun hb => h3 (hb' hb).2⟩
    simp only [GTermPattern.metas_func, List.mem_flatMap]
    exact ⟨b, by simp, h2 v hv⟩

/-! ## A pattern without variables matches itself -/

/-- **A list matches itself element by element** (`matchDistinct`), where each element matches
itself without new bindings. -/
theorem mem_matchDistinct_self
    {m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    {σ : Bindings Sig} :
    ∀ L : List Sig.GTermPattern, (∀ r ∈ L, σ ∈ m r r σ) → (σ, []) ∈ matchDistinct m L L σ
  | [], _ => by simp [matchDistinct]
  | r :: rs, h => by
      simp only [matchDistinct]
      refine List.mem_flatMap.mpr ⟨(r, 0), by simp [List.zipIdx_cons], ?_⟩
      refine List.mem_flatMap.mpr ⟨σ, h r List.mem_cons_self, ?_⟩
      simpa using mem_matchDistinct_self rs fun r' hr' => h r' (List.mem_cons_of_mem _ hr')

/-- **The elements of a spine without variables match themselves** (`matchElems`): none of them
is a variable to share the rest, and each matches its copy. -/
theorem mem_matchElems_self {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {f : Sig.FunSym}
    {m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    {L : List Sig.GTermPattern} {σ : Bindings Sig} (capped : Bool)
    (hv : ∀ q ∈ L, ∀ v ∈ q.metas, vars.contains v = false) (hm : ∀ r ∈ L, σ ∈ m r r σ) :
    σ ∈ matchElems vars eq f m L L σ capped := by
  have hnot : ∀ r ∈ L, ∀ v, r = .metaVar v → v ∉ vars := fun r hr v hrv => by
    have := hv r hr v (by subst hrv; simp [GTermPattern.metas])
    simpa using this
  have hnil : ∀ g : Sig.GTermPattern → Option TermMetaId, (∀ r ∈ L, g r = none) →
      L.filterMap g = [] := fun g hg => List.filterMap_eq_nil_iff.mpr hg
  have hself : ∀ P : Sig.GTermPattern → Bool, (∀ r ∈ L, P r = true) → L.filter P = L :=
    fun P hP => List.filter_eq_self.mpr hP
  unfold matchElems
  dsimp only
  rw [hnil, hself]
  · refine List.mem_flatMap.mpr ⟨(σ, []), mem_matchDistinct_self L hm, ?_⟩
    simp [removeEach]
  · intro r hr
    cases r with
    | metaVar v => simp [hnot _ hr v rfl]
    | _ => rfl
  · intro r hr
    cases r with
    | metaVar v => simp [hnot _ hr v rfl]
    | _ => rfl

/-- **Arguments matched one by one** (the congruent case of `matchModAC`): where each argument
matches itself without new bindings, the bindings survive the fold. -/
theorem mem_foldl_self {m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    {σ : Bindings Sig} :
    ∀ (qs : List Sig.GTermPattern) (L : List (Bindings Sig)), σ ∈ L → (∀ q ∈ qs, σ ∈ m q q σ) →
      σ ∈ (qs.zip qs).foldl (fun σs (x : Sig.GTermPattern × Sig.GTermPattern) =>
        σs.flatMap (m x.1 x.2)) L
  | [], L, hL, _ => by simpa using hL
  | q :: qs, L, hL, h => by
      simp only [List.zip_cons_cons, List.foldl_cons]
      exact mem_foldl_self qs _ (List.mem_flatMap.mpr ⟨σ, hL, h q List.mem_cons_self⟩)
        fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

/-- **A pattern without the variables `vars` matches itself**, binding nothing, at enough fuel,
where its AC applications have two arguments. -/
theorem mem_matchModAC_self {acs : List Sig.FunSym} {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} (capped : Bool) :
    ∀ (fuel : Nat) (p : Sig.GTermPattern) (σ : Bindings Sig), patSize p ≤ fuel →
      acBinary acs p = true → (∀ v ∈ p.metas, vars.contains v = false) →
      σ ∈ matchModAC acs vars eq capped fuel p p σ
  | 0, p, _, h, _, _ => absurd h (by have := one_le_patSize p; omega)
  | fuel + 1, p, σ, hs, hb, hv => by
      cases p with
      | metaVar v =>
          have : v ∉ vars := by simpa using hv v (by simp [GTermPattern.metas])
          simp [matchModAC, this]
      | fresh n => simp [matchModAC]
      | const c => simp [matchModAC]
      | func f ps =>
          simp only [matchModAC, ne_eq, not_true_eq_false, ↓reduceIte]
          split
          · -- an AC symbol: the spines' elements match themselves
            rename_i hac
            have hb2 : ps.length = 2 := by
              simp only [acBinary, acBinaryList_eq, Bool.and_eq_true, Bool.or_eq_true,
                Bool.not_eq_true', beq_iff_eq] at hb
              rcases hb.1 with h | h
              · rw [hac] at h; cases h
              · exact h
            obtain ⟨a, b, rfl⟩ : ∃ a b, ps = [a, b] := by
              match ps, hb2 with
              | [a, b], _ => exact ⟨a, b, rfl⟩
            refine mem_matchElems_self capped (fun q hq v hvq => ?_) fun r hr => ?_
            · obtain ⟨-, hm, -⟩ := patSize_lt_of_mem_acElems (acs := acs) hq
              exact hv v (hm v hvq)
            · obtain ⟨hlt, hm, hb'⟩ := patSize_lt_of_mem_acElems (acs := acs) hr
              exact mem_matchModAC_self capped fuel r σ (by omega) (hb' hb) fun v hvr =>
                hv v (hm v hvr)
          · -- a congruent symbol: argument by argument
            refine mem_foldl_self ps [σ] List.mem_cons_self fun q hq => ?_
            have hq' := patSize_le_of_mem (f := f) hq
            have hbq : acBinary acs q = true := by
              simp only [acBinary, acBinaryList_eq, Bool.and_eq_true, List.all_eq_true] at hb
              exact hb.2 q hq
            exact mem_matchModAC_self capped fuel q σ (by omega) hbq fun v hvq =>
              hv v (by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hvq⟩)

/-! ## Matching the instances of a pattern -/

/-- **The bindings agree with `τ`** at the variables of `vars` they bind. -/
def Agrees (vars : List TermMetaId) (τ : TermMetaId → Sig.GTermPattern) (σ : Bindings Sig) :
    Prop :=
  ∀ v t, vars.contains v = true → σ.lookup v = some t → t = τ v

/-- **`σ'` is `σ` with the values of `τ` at the variables `S`** that `σ` leaves unbound. -/
def ExtendsAt (τ : TermMetaId → Sig.GTermPattern) (S : TermMetaId → Bool)
    (σ σ' : Bindings Sig) : Prop :=
  ∀ v, σ'.lookup v = (σ.lookup v).or (if S v then some (τ v) else none)

theorem ExtendsAt.refl {τ : TermMetaId → Sig.GTermPattern} {S : TermMetaId → Bool}
    {σ : Bindings Sig} (h : ∀ v, S v = false) : ExtendsAt τ S σ σ := by
  intro v; cases σ.lookup v <;> simp [h v]

theorem ExtendsAt.trans {τ : TermMetaId → Sig.GTermPattern} {S S' : TermMetaId → Bool}
    {σ σ' σ'' : Bindings Sig} (h : ExtendsAt τ S σ σ') (h' : ExtendsAt τ S' σ' σ'') :
    ExtendsAt τ (fun v => S v || S' v) σ σ'' := by
  intro v
  rw [h' v, h v]
  show _ = (σ.lookup v).or (if (S v || S' v) = true then some (τ v) else none)
  cases σ.lookup v <;> cases S v <;> cases S' v <;> rfl

theorem ExtendsAt.congr {τ : TermMetaId → Sig.GTermPattern} {S S' : TermMetaId → Bool}
    {σ σ' : Bindings Sig} (h : ExtendsAt τ S σ σ') (hS : ∀ v, S v = S' v) :
    ExtendsAt τ S' σ σ' := by
  intro v; rw [h v, hS v]

theorem Agrees.extendsAt {vars : List TermMetaId} {τ : TermMetaId → Sig.GTermPattern}
    {S : TermMetaId → Bool} {σ σ' : Bindings Sig} (hσ : Agrees vars τ σ)
    (h : ExtendsAt τ S σ σ') : Agrees vars τ σ' := by
  intro v t hv ht
  rw [h v] at ht
  cases hl : σ.lookup v with
  | some t' => rw [hl] at ht; cases ht; exact hσ v _ hv hl
  | none => rw [hl] at ht; split at ht <;> simp_all

/-- **A fold of matchers finds an extension at every step**: where each step extends a binding
with the invariant `I` of the steps done to one with the invariant of one more, the fold of the
steps from a list holding such a binding holds one with the invariant of all of them. -/
theorem exists_mem_foldl {X : Type} {m : X → Bindings Sig → List (Bindings Sig)}
    (I : List X → Bindings Sig → Prop) :
    ∀ (xs done : List X) (L : List (Bindings Sig)) (σ : Bindings Sig), σ ∈ L → I done σ →
      (∀ x ∈ xs, ∀ done σ, I done σ → ∃ σ' ∈ m x σ, I (done ++ [x]) σ') →
      ∃ σ' ∈ xs.foldl (fun σs x => σs.flatMap (m x)) L, I (done ++ xs) σ'
  | [], done, L, σ, hL, hI, _ => ⟨σ, by simpa using hL, by simpa using hI⟩
  | x :: xs, done, L, σ, hL, hI, h => by
      obtain ⟨σ', hσ', hI'⟩ := h x List.mem_cons_self done σ hI
      obtain ⟨σ'', hm, hI''⟩ := exists_mem_foldl I xs (done ++ [x]) _ σ'
        (List.mem_flatMap.mpr ⟨σ, hL, hσ'⟩) hI' fun y hy => h y (List.mem_cons_of_mem _ hy)
      exact ⟨σ'', by simpa using hm, by simpa using hI''⟩

theorem zip_map_self {α β : Type} (f : α → β) :
    ∀ l : List α, l.zip (l.map f) = l.map fun a => (a, f a)
  | [] => rfl
  | a :: l => by simp [zip_map_self f l]

/-- **Arguments matched one by one find the instance of each**: where each argument of `ps`,
matched by `m` against its instance at `τ` from bindings that agree with `τ`, extends them by `τ`
at its variables, the fold of the arguments' matchers extends `σ` by `τ` at the variables of all
of them. -/
theorem foldl_complete {vars : List TermMetaId} {τ : TermMetaId → Sig.GTermPattern}
    {m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    {ps : List Sig.GTermPattern} {σ : Bindings Sig} (hσ : Agrees vars τ σ)
    (hm : ∀ q ∈ ps, ∀ σ₁, Agrees vars τ σ₁ → ∃ σ₂ ∈ m q (q.subst (instVars vars τ)) σ₁,
      ExtendsAt τ (fun v => vars.contains v && q.metas.contains v) σ₁ σ₂) :
    ∃ σ' ∈ (ps.zip (ps.map (·.subst (instVars vars τ)))).foldl
        (fun σs (x : Sig.GTermPattern × Sig.GTermPattern) => σs.flatMap (m x.1 x.2)) [σ],
      ExtendsAt τ (fun v => vars.contains v && (ps.flatMap GTermPattern.metas).contains v)
        σ σ' := by
  rw [zip_map_self]
  obtain ⟨σ', hm', -, hext⟩ := exists_mem_foldl
    (m := fun (x : Sig.GTermPattern × Sig.GTermPattern) => m x.1 x.2)
    (fun done σ' => Agrees vars τ σ' ∧ ExtendsAt τ (fun v => vars.contains v
      && (done.flatMap fun x => x.1.metas).contains v) σ σ')
    (ps.map fun q => (q, q.subst (instVars vars τ))) [] [σ] σ List.mem_cons_self
    ⟨hσ, ExtendsAt.refl fun w => by simp⟩ fun x hx done σ₁ ⟨hσ₁, hext₁⟩ => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      obtain ⟨σ₂, hm₂, hext₂⟩ := hm q hq σ₁ hσ₁
      refine ⟨σ₂, hm₂, hσ₁.extendsAt hext₂, (hext₁.trans hext₂).congr fun v => ?_⟩
      by_cases ha : v ∈ vars <;> by_cases hb : v ∈ done.flatMap (fun x => x.1.metas) <;>
        by_cases hc : v ∈ q.metas <;> simp [ha, hb, hc]
  exact ⟨σ', hm', hext.congr fun v => by simp [List.flatMap_map]⟩

/-- **Matching modulo AC finds every instance of a pattern**: matched against its instance at
`τ`, a pattern whose variables `vars` stand at congruent positions only (`varsCongruent`) and whose
AC applications have two arguments (`acBinary`) gets the bindings that extend `σ` by `τ` at its
variables, where `σ` agrees with `τ` and `eq` is reflexive. -/
theorem matchModAC_complete {acs : List Sig.FunSym} {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {capped : Bool}
    {τ : TermMetaId → Sig.GTermPattern} (heq : ∀ t, eq t t = true) :
    ∀ (fuel : Nat) (p : Sig.GTermPattern) (σ : Bindings Sig), patSize p ≤ fuel →
      acBinary acs p = true → varsCongruent acs vars p = true → Agrees vars τ σ →
      ∃ σ' ∈ matchModAC acs vars eq capped fuel p (p.subst (instVars vars τ)) σ,
        ExtendsAt τ (fun v => vars.contains v && p.metas.contains v) σ σ'
  | 0, p, _, h, _, _, _ => absurd h (by have := one_le_patSize p; omega)
  | fuel + 1, p, σ, hs, hb, hc, hσ => by
      cases p with
      | metaVar v =>
          by_cases hv : v ∈ vars
          · have hvc : vars.contains v = true := by simpa using hv
            cases hl : σ.lookup v with
            | some t =>
                have ht := hσ v t hvc hl
                subst ht
                refine ⟨σ, by simp [matchModAC, instVars, hv, hl, heq], fun w => ?_⟩
                by_cases hw : w = v
                · subst hw; simp [hl]
                · cases h : σ.lookup w <;> simp [hw]
            | none =>
                refine ⟨(v, τ v) :: σ, by simp [matchModAC, instVars, hv, hl], fun w => ?_⟩
                by_cases hw : v = w
                · subst hw; simp [hl, hv]
                · cases h : σ.lookup w <;> simp [hw, Ne.symm hw, h]
          · refine ⟨σ, by simp [matchModAC, instVars, hv], ExtendsAt.refl fun w => ?_⟩
            by_cases hw : w = v
            · subst hw; simpa using hv
            · simp [hw]
      | fresh n => exact ⟨σ, by simp [matchModAC], ExtendsAt.refl fun w => by simp⟩
      | const c => exact ⟨σ, by simp [matchModAC], ExtendsAt.refl fun w => by simp⟩
      | func f ps =>
          by_cases hac : acs.contains f = true
          · -- an AC application: no variable below it, so its instance is itself
            have hnv : ∀ v ∈ (GTermPattern.func f ps).metas, vars.contains v = false := by
              simp only [varsCongruent, hac, ↓reduceIte, List.all_eq_true, Bool.not_eq_true'] at hc
              exact hc
            have hsub : (GTermPattern.func f ps).subst (instVars vars τ) = .func f ps :=
              Checker.subst_eq_self _ fun m hm => by
                have : m ∉ vars := by simpa using hnv m hm
                simp [instVars, this]
            refine ⟨σ, ?_, ExtendsAt.refl fun w => ?_⟩
            · rw [hsub]; exact mem_matchModAC_self capped (fuel + 1) _ σ hs hb hnv
            · cases hw : (GTermPattern.func f ps).metas.contains w
              · simp
              · have : w ∉ vars := by simpa using hnv w (by simpa using hw)
                simp [this]
          · -- a congruent application: argument by argument
            have hc' : ∀ q ∈ ps, varsCongruent acs vars q = true := by
              simp only [varsCongruent, hac, Bool.false_eq_true, ↓reduceIte, varsCongruentList_eq,
                List.all_eq_true] at hc
              exact hc
            have hb' : ∀ q ∈ ps, acBinary acs q = true := by
              simp only [acBinary, acBinaryList_eq, Bool.and_eq_true, List.all_eq_true] at hb
              exact hb.2
            simp only [GTermPattern.subst_func, matchModAC, ne_eq, not_true_eq_false,
              ↓reduceIte, hac, Bool.false_eq_true, List.length_map, GTermPattern.metas_func]
            exact foldl_complete hσ fun q hq σ₁ hσ₁ => matchModAC_complete heq fuel q σ₁
              (by have := patSize_le_of_mem (f := f) hq; omega) (hb' q hq) (hc' q hq) hσ₁

/-! ## The guards' matchers -/

/-- The variables of `xs` that the bindings `σ` leave unbound: those a guard's matcher binds. -/
@[expose] def unboundIn (xs : List TermMetaId) (σ : Bindings Sig) : List TermMetaId :=
  xs.filter fun x => (σ.lookup x).isNone

/-- The bindings agree with every `τ` at the variables they leave unbound: they bind none. -/
theorem agrees_unboundIn (xs : List TermMetaId) (τ : TermMetaId → Sig.GTermPattern)
    (σ : Bindings Sig) : Agrees (unboundIn xs σ) τ σ := by
  intro v t hv ht
  simp [unboundIn, ht] at hv

/-- **A guard matched modulo the theory finds the instance of its normal form**
(`matchActModE`): where the observation's normal form is the instance at `τ` of the guard's
normal form `P`, at its unbound variables, and `P` has its variables at congruent positions only,
with AC applications of two arguments, the matcher extends `σ` by `τ` at `P`'s unbound variables.
Both normal forms are taken at the offset `off`; that two terms equal modulo the theory have one
normal form there is `normPatAt_eq_of_openEq`. -/
theorem matchActModE_complete {T : GTheory Sig} {acs : List Sig.FunSym}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n off : Nat} {xs : List TermMetaId}
    {G P : GActionPattern Sig} {σ : Bindings Sig} {capped : Bool}
    {τ : TermMetaId → Sig.GTermPattern}
    (hP : normActPat T off (resolveAct defs n (G.subst σ.toSubst)) = P)
    (hb : ∀ p ∈ P.termArgs, acBinary acs p = true)
    (hc : ∀ p ∈ P.termArgs, varsCongruent acs (unboundIn xs σ) p = true) :
    ∃ σ' ∈ matchActModE T acs defs n off xs G (P.subst (instVars (unboundIn xs σ) τ)) σ capped,
      ExtendsAt τ (fun v => (unboundIn xs σ).contains v && P.metas.contains v) σ σ' := by
  have heq : ∀ t : Sig.GTermPattern, (decide (t = t) || openEq T t t) = true := by simp
  unfold matchActModE
  dsimp only
  rw [hP]
  cases P with
  | Fresh p =>
      exact matchModAC_complete heq (patSize p) p σ (Nat.le_refl _) (hb p (by simp [GActionPattern.termArgs]))
        (hc p (by simp [GActionPattern.termArgs])) (agrees_unboundIn xs τ σ)
  | K p =>
      exact matchModAC_complete heq (patSize p) p σ (Nat.le_refl _) (hb p (by simp [GActionPattern.termArgs]))
        (hc p (by simp [GActionPattern.termArgs])) (agrees_unboundIn xs τ σ)
  | KU p =>
      exact matchModAC_complete heq (patSize p) p σ (Nat.le_refl _) (hb p (by simp [GActionPattern.termArgs]))
        (hc p (by simp [GActionPattern.termArgs])) (agrees_unboundIn xs τ σ)
  | ProtoAction a ps =>
      simp only [GActionPattern.subst, ne_eq, not_true_eq_false, decide_false, Bool.false_or,
        List.length_map, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        GActionPattern.metas_ProtoAction]
      exact foldl_complete (agrees_unboundIn xs τ σ) fun q hq σ₁ hσ₁ =>
        matchModAC_complete heq (patSize q) q σ₁ (Nat.le_refl _)
          (hb q (by simpa [GActionPattern.termArgs] using hq))
          (hc q (by simpa [GActionPattern.termArgs] using hq)) hσ₁

/-- Whether a side of an equation guard has a binder of `xs` that `σ` leaves unbound, as the
equation guards' matcher asks (`matchEqGuard`). -/
@[expose] def unfixedIn (xs : List TermMetaId) (σ : Bindings Sig) (p : Sig.GTermPattern) : Bool :=
  p.metas.any fun y => xs.contains y && (σ.lookup y).isNone

/-- **An equation guard matched modulo the theory finds the instance of its normal form**
(`matchEqGuard`): at a guard `pat = fixed` or `fixed = pat` whose side `fixed` has no unbound
binder and whose side `pat` has one, where both sides, the bindings applied and the definitions
substituted, are normalized at the offset `off` above both, the normal form of `fixed` is the
instance at `τ` of the normal form `P` of `pat`, at its unbound variables, and `P` has its
variables at congruent positions only, with AC applications of two arguments, the matcher modulo
the theory reads the guard, and among its extensions is the extension of `σ` by `τ` at `P`'s
unbound variables, or one the theory equates with it (`sameBindingsModE`): a syntactic extension,
which the matcher takes instead. -/
theorem matchEqGuard_complete {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} {pat fixed : Sig.GTermPattern} {e : FormulaAtom Sig}
    {off : Nat} {P : Sig.GTermPattern} {τ : TermMetaId → Sig.GTermPattern}
    (he : e = .mEq pat fixed ∨ e = .mEq fixed pat)
    (hpat : unfixedIn xs σ pat = true) (hfixed : unfixedIn xs σ fixed = false)
    (hoff : max (resolveN defs n (pat.subst σ.toSubst)).freshCeil
      (resolveN defs n (fixed.subst σ.toSubst)).freshCeil = off)
    (hP : normPatAt T off (resolveN defs n (pat.subst σ.toSubst)) = P)
    (hQ : normPatAt T off (resolveN defs n (fixed.subst σ.toSubst))
      = P.subst (instVars (unboundIn xs σ) τ))
    (hb : acBinary acs.get P = true) (hc : varsCongruent acs.get (unboundIn xs σ) P = true) :
    ∃ bs, matchEqGuard T acs true defs n xs is capped σ ρ e = some bs ∧
      ∃ σ', ExtendsAt τ (fun v => (unboundIn xs σ).contains v && P.metas.contains v) σ σ' ∧
        ∃ σ'', (σ'', ρ) ∈ bs ∧ (σ'' = σ' ∨ sameBindingsModE T defs n σ'' σ' = true) := by
  obtain ⟨σ', hσ', hext⟩ := matchModAC_complete (acs := acs.get) (capped := capped)
    (eq := fun p q => decide (p = q) || openEq T p q) (τ := τ) (by simp) (patSize P) P σ (Nat.le_refl _)
    hb hc (agrees_unboundIn xs τ σ)
  simp only [unfixedIn] at hpat hfixed
  -- the matcher reads the guard, `pat` against the value of `fixed`
  have key : ∀ syn : List (Bindings Sig), ∃ σ'' : Bindings Sig,
      (σ'', ρ) ∈ (syn ++ (matchModAC acs.get (unboundIn xs σ)
        (fun p q => decide (p = q) || openEq T p q) capped (patSize P) P
          (P.subst (instVars (unboundIn xs σ) τ)) σ).filter fun σ' =>
            !syn.any (sameBindingsModE T defs n · σ')).map (·, ρ) ∧
        (σ'' = σ' ∨ sameBindingsModE T defs n σ'' σ' = true) := by
    intro syn
    cases hs : syn.any (sameBindingsModE T defs n · σ') with
    | false =>
        exact ⟨σ', List.mem_map.mpr ⟨σ', List.mem_append_right _
          (List.mem_filter.mpr ⟨hσ', by simp [hs]⟩), rfl⟩, .inl rfl⟩
    | true =>
        obtain ⟨σ'', h1, h2⟩ := List.any_eq_true.mp hs
        exact ⟨σ'', List.mem_map.mpr ⟨σ'', List.mem_append_left _ h1, rfl⟩, .inr h2⟩
  rcases he with rfl | rfl
  · simp only [matchEqGuard, hpat, hfixed, Bool.not_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [hoff, hP, hQ]
    exact ⟨_, rfl, σ', hext, key _⟩
  · simp only [matchEqGuard, hpat, hfixed, Bool.not_true, Bool.not_false, Bool.false_and,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hoff, hP, hQ]
    exact ⟨_, rfl, σ', hext, key _⟩

/-! ## A run of the guards' matcher modulo the theory -/

/-- **A run of the guards' matcher** (`findGuardMatch`) through the observations `obs` it reads:
each guard `G @ #i` in turn, matched against an observation `A @ #s` of the same head, at a slot
that agrees with what `#i` is bound to, from the bindings `σ`/`ρ` to `σf`/`ρf`.  A step matches
syntactically, or, at an observation with a normal form, by `modE` against that normal form, at a
matcher that `same` does not equate with the syntactic one: the matcher tries those. -/
inductive ModRun (obs : List (GActionPattern Sig × TimeMetaId × Option (Thunk (GActionPattern Sig))))
    (modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig))
    (same : Bindings Sig → Bindings Sig → Bool) :
    List (GActionPattern Sig × TimeMetaId) → Bindings Sig → List (TimeMetaId × TimeMetaId) →
      Bindings Sig → List (TimeMetaId × TimeMetaId) → Prop
  | nil {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)} : ModRun obs modE same [] σ ρ σ ρ
  | syn {G : GActionPattern Sig} {i : TimeMetaId} {gs : List (GActionPattern Sig × TimeMetaId)}
      {σ σ' σf : Bindings Sig} {ρ ρf : List (TimeMetaId × TimeMetaId)} {A : GActionPattern Sig}
      {s : TimeMetaId} {An : Option (Thunk (GActionPattern Sig))} :
      (A, s, An) ∈ obs → G.sameHead A = true → (ρ.all fun b => b.1 != i || b.2 == s) = true →
      matchActionPat G A σ = some σ' →
      ModRun obs modE same gs σ' (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ) σf ρf →
      ModRun obs modE same ((G, i) :: gs) σ ρ σf ρf
  | mod {G : GActionPattern Sig} {i : TimeMetaId} {gs : List (GActionPattern Sig × TimeMetaId)}
      {σ σ' σf : Bindings Sig} {ρ ρf : List (TimeMetaId × TimeMetaId)} {A : GActionPattern Sig}
      {s : TimeMetaId} {An : Thunk (GActionPattern Sig)} :
      (A, s, some An) ∈ obs → G.sameHead A = true → (ρ.all fun b => b.1 != i || b.2 == s) = true →
      σ' ∈ modE G An.get σ → (matchActionPat G A σ).any (same · σ') = false →
      ModRun obs modE same gs σ' (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ) σf ρf →
      ModRun obs modE same ((G, i) :: gs) σ ρ σf ρf

/-- **A matcher that finds nothing finds nothing at the end of any of its runs**, modulo the
theory as syntactically: where `findGuardMatch` returns `none`, its continuation returns `none` at
the bindings every run ends with. -/
theorem findGuardMatch_eq_none_of_modRun {α : Type}
    {obs : List (GActionPattern Sig × TimeMetaId × Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → Option α}
    {gs : List (GActionPattern Sig × TimeMetaId)} {σ σf : Bindings Sig}
    {ρ ρf : List (TimeMetaId × TimeMetaId)} (hr : ModRun obs modE same gs σ ρ σf ρf)
    (h : findGuardMatch obs modE same p gs σ ρ = none) : p σf ρf = none := by
  induction hr with
  | nil => simpa [findGuardMatch] using h
  | @syn G i gs σ σ' σf ρ ρf A s An hA hhead hρ hm _ ih =>
      apply ih
      unfold findGuardMatch at h
      have h1 := List.findSome?_eq_none_iff.mp h _ hA
      simp only [hhead, hρ, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hm, Option.bind_some] at h1
      split at h1
      · cases h1
      · assumption
  | @mod G i gs σ σ' σf ρ ρf A s An hA hhead hρ hm hsame _ ih =>
      apply ih
      unfold findGuardMatch at h
      have h1 := List.findSome?_eq_none_iff.mp h _ hA
      simp only [hhead, hρ, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Option.bind_some] at h1
      split at h1
      · cases h1
      · exact List.findSome?_eq_none_iff.mp h1 σ'
          (List.mem_filter.mpr ⟨hm, by simp [hsame]⟩)


/-! ## The cap on the ways to share an AC subject's elements

A capped matcher (`capped`, `dealCap`) gives up where an AC pattern's unbound variables could
share the subject's remaining elements in too many ways; the uncapped one, in the search's last
tier, does not.  Every matcher the capped one finds, the uncapped one finds too. -/

/-- Distinct elements matched by `m` are matched by a matcher `m'` that finds more. -/
theorem mem_matchDistinct_mono
    {m m' : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    (hm : ∀ p s σ, ∀ σ' ∈ m p s σ, σ' ∈ m' p s σ) :
    ∀ (rs ss : List Sig.GTermPattern) (σ : Bindings Sig),
      ∀ r ∈ matchDistinct m rs ss σ, r ∈ matchDistinct m' rs ss σ
  | [], _, _, r, hr => hr
  | r :: rs, ss, σ, x, hx => by
      simp only [matchDistinct, List.mem_flatMap] at hx ⊢
      obtain ⟨sk, hsk, σ', hσ', hx⟩ := hx
      exact ⟨sk, hsk, σ', hm _ _ _ _ hσ', mem_matchDistinct_mono hm rs _ σ' x hx⟩

/-- **The elements of an AC pattern matched with the cap are matched without it**, by a matcher
`m'` that finds more than `m`. -/
theorem mem_matchElems_uncapped {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {f : Sig.FunSym}
    {m m' : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    (hm : ∀ p s σ, ∀ σ' ∈ m p s σ, σ' ∈ m' p s σ) {ps ss : List Sig.GTermPattern}
    {σ : Bindings Sig} {capped : Bool} :
    ∀ σ' ∈ matchElems vars eq f m ps ss σ capped, σ' ∈ matchElems vars eq f m' ps ss σ false := by
  intro σ' h
  unfold matchElems at h ⊢
  simp only [List.mem_flatMap] at h ⊢
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, mem_matchDistinct_mono hm _ _ _ r hr, ?_⟩
  revert h
  generalize removeEach eq _ r.2 = o
  cases o with
  | none => simp
  | some rest =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split
      · simp
      · split
        · exact id
        · split
          · simp
          · exact id

/-- A fold of matchers each of which finds no more than another finds no more than the fold of
the others, from a list of no more bindings. -/
theorem mem_foldl_mono {X : Type} {m m' : X → Bindings Sig → List (Bindings Sig)}
    (hm : ∀ x σ, ∀ σ' ∈ m x σ, σ' ∈ m' x σ) :
    ∀ (xs : List X) (L L' : List (Bindings Sig)), (∀ σ ∈ L, σ ∈ L') →
      ∀ σ ∈ xs.foldl (fun σs x => σs.flatMap (m x)) L,
        σ ∈ xs.foldl (fun σs x => σs.flatMap (m' x)) L'
  | [], _, _, hL => hL
  | x :: xs, L, L', hL => by
      simp only [List.foldl_cons]
      refine mem_foldl_mono hm xs _ _ fun σ hσ => ?_
      obtain ⟨σ₀, h0, h1⟩ := List.mem_flatMap.mp hσ
      exact List.mem_flatMap.mpr ⟨σ₀, hL σ₀ h0, hm x σ₀ σ h1⟩

/-- **Matching modulo AC with the cap finds no matcher the matching without it misses.** -/
theorem mem_matchModAC_uncapped {acs : List Sig.FunSym} {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {capped : Bool} :
    ∀ (fuel : Nat) (p s : Sig.GTermPattern) (σ : Bindings Sig),
      ∀ σ' ∈ matchModAC acs vars eq capped fuel p s σ,
        σ' ∈ matchModAC acs vars eq false fuel p s σ
  | 0, _, _, _, _, h => by simp [matchModAC] at h
  | fuel + 1, p, s, σ, σ', h => by
      cases p with
      | metaVar v => simpa [matchModAC] using h
      | fresh n => simpa [matchModAC] using h
      | const c => simpa [matchModAC] using h
      | func f ps =>
          cases s with
          | func g ss =>
              simp only [matchModAC] at h ⊢
              split at h
              · simp at h
              rename_i hfg
              simp only [hfg, ↓reduceIte]
              split at h
              · rename_i hac
                simp only [hac, ↓reduceIte]
                exact mem_matchElems_uncapped (fun p s σ σ' h' =>
                  mem_matchModAC_uncapped fuel p s σ σ' h') σ' h
              · rename_i hac
                simp only [hac, Bool.false_eq_true, ↓reduceIte]
                split at h
                · simp at h
                rename_i hl
                simp only [hl, ↓reduceIte]
                exact mem_foldl_mono (m := fun (x : Sig.GTermPattern × Sig.GTermPattern) =>
                    matchModAC acs vars eq capped fuel x.1 x.2)
                  (m' := fun (x : Sig.GTermPattern × Sig.GTermPattern) =>
                    matchModAC acs vars eq false fuel x.1 x.2)
                  (fun x σ σ' h' => mem_matchModAC_uncapped fuel x.1 x.2 σ σ' h')
                  (ps.zip ss) [σ] [σ] (fun _ h => h) σ' h
          | metaVar _ => simp [matchModAC] at h
          | fresh _ => simp [matchModAC] at h
          | const _ => simp [matchModAC] at h

/-- **A guard matched modulo the theory with the cap gets no matcher it misses without.** -/
theorem mem_matchActModE_uncapped {T : GTheory Sig} {acs : List Sig.FunSym}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n off : Nat} {xs : List TermMetaId}
    {G An : GActionPattern Sig} {σ : Bindings Sig} {capped : Bool} :
    ∀ σ' ∈ matchActModE T acs defs n off xs G An σ capped,
      σ' ∈ matchActModE T acs defs n off xs G An σ false := by
  intro σ' h
  unfold matchActModE at h ⊢
  dsimp only at h ⊢
  generalize normActPat T off (resolveAct defs n (G.subst σ.toSubst)) = P at h ⊢
  cases P <;> cases An <;> (try dsimp only at h ⊢)
  all_goals try first
    | exact mem_matchModAC_uncapped _ _ _ _ _ h
    | (simp at h; done)
  split at h
  · simp at h
  · rename_i hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact mem_foldl_mono (m := fun (x : Sig.GTermPattern × Sig.GTermPattern) =>
        matchModAC acs (xs.filter fun x => (σ.lookup x).isNone)
          (fun p q => decide (p = q) || openEq T p q) capped (patSize x.1) x.1 x.2)
      (m' := fun (x : Sig.GTermPattern × Sig.GTermPattern) =>
        matchModAC acs (xs.filter fun x => (σ.lookup x).isNone)
          (fun p q => decide (p = q) || openEq T p q) false (patSize x.1) x.1 x.2)
      (fun x σ σ' h' => mem_matchModAC_uncapped _ x.1 x.2 σ σ' h') _ [σ] [σ]
      (fun _ h => h) σ' h

/-! The equation guards' matcher reads a guard alike whether it matches modulo the theory and
whatever the cap; matching modulo the theory, and without the cap, it finds no fewer extensions.
`MatchesMore modE capped modE' capped'` says that the matcher with `modE'` and `capped'` finds every
extension the one with `modE` and `capped` finds. -/

/-- **The equation guards' matcher with `modE'` and `capped'` finds what the one with `modE` and
`capped` finds**: it matches modulo the theory where the other does, and, where it does, without
the cap or with the same cap. -/
@[expose] def MatchesMore (modE capped modE' capped' : Bool) : Prop :=
  modE = true → modE' = true ∧ (capped' = false ∨ capped' = capped)

/-- **An equation guard is read alike whether it is matched modulo the theory and whatever the
cap**: the matcher reads it once a side has no unbound binder. -/
theorem matchEqGuard_eq_none_iff {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {modE modE' : Bool} {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    {xs : List TermMetaId} {is : List TimeMetaId} {capped capped' : Bool} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} {e : FormulaAtom Sig} :
    matchEqGuard T acs modE defs n xs is capped σ ρ e = none ↔
      matchEqGuard T acs modE' defs n xs is capped' σ ρ e = none := by
  cases e with
  | mEq s t =>
      simp only [matchEqGuard]
      split
      · simp
      · split <;> simp
  | tEq i j => exact Iff.rfl
  | action _ _ => exact Iff.rfl
  | tLt _ _ => exact Iff.rfl

/-- **An equation guard matched by a matcher that finds more gives no fewer extensions**
(`MatchesMore`). -/
theorem mem_matchEqGuard_mono {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {modE modE' : Bool} {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    {xs : List TermMetaId} {is : List TimeMetaId} {capped capped' : Bool} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} {e : FormulaAtom Sig}
    {bs bs' : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (hmore : MatchesMore modE capped modE' capped')
    (h : matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs)
    (h' : matchEqGuard T acs modE' defs n xs is capped' σ ρ e = some bs') :
    ∀ b ∈ bs, b ∈ bs' := by
  cases e with
  | mEq s t =>
      simp only [matchEqGuard] at h h'
      split at h
      · rename_i hc
        simp only [hc, ↓reduceIte, Option.some.injEq] at h h'
        subst h; subst h'
        exact fun b hb => hb
      · rename_i hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at h'
        split at h
        · cases h
        · rename_i hc2
          simp only [hc2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h h'
          subst h; subst h'
          intro b hb
          simp only [List.mem_map, List.mem_append] at hb ⊢
          obtain ⟨σ', hσ', rfl⟩ := hb
          refine ⟨σ', ?_, rfl⟩
          rcases hσ' with hσ' | hσ'
          · exact .inl hσ'
          · right
            cases modE
            · simp at hσ'
            · obtain ⟨rfl, hc⟩ := hmore rfl
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_filter]
                at hσ' ⊢
              refine ⟨?_, hσ'.2⟩
              rcases hc with rfl | rfl
              · exact mem_matchModAC_uncapped _ _ _ _ _ hσ'.1
              · exact hσ'.1
  | tEq i j =>
      have : matchEqGuard T acs modE defs n xs is capped σ ρ (.tEq i j)
          = matchEqGuard T acs modE' defs n xs is capped' σ ρ (.tEq i j) := rfl
      rw [this, h'] at h
      cases h
      exact fun b hb => hb
  | action A s =>
      simp only [matchEqGuard, Option.some.injEq] at h h'
      subst h; subst h'
      exact fun b hb => hb
  | tLt i j =>
      simp only [matchEqGuard, Option.some.injEq] at h h'
      subst h; subst h'
      exact fun b hb => hb

/-- **A pass over the equation guards by a matcher that finds more gives no fewer extensions**
(`mem_matchEqGuard_mono`, at each guard). -/
theorem mem_matchEqGuardsPass_mono {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {modE modE' : Bool} {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    {xs : List TermMetaId} {is : List TimeMetaId} {capped capped' : Bool}
    (hmore : MatchesMore modE capped modE' capped') :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      ∀ r ∈ matchEqGuardsPass T acs modE defs n xs is capped es σ ρ,
        r ∈ matchEqGuardsPass T acs modE' defs n xs is capped' es σ ρ
  | [], _, _, _, h => h
  | e :: es, σ, ρ, r, h => by
      simp only [matchEqGuardsPass] at h ⊢
      cases hc : matchEqGuard T acs modE defs n xs is capped σ ρ e with
      | none =>
          rw [hc] at h
          rw [(matchEqGuard_eq_none_iff (modE' := modE') (capped' := capped')).mp hc]
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
          exact List.mem_map.mpr ⟨r', mem_matchEqGuardsPass_mono hmore es σ ρ r' hr', rfl⟩
      | some bs =>
          rw [hc] at h
          cases hc' : matchEqGuard T acs modE' defs n xs is capped' σ ρ e with
          | none =>
              rw [← matchEqGuard_eq_none_iff (modE := modE) (capped := capped), hc] at hc'
              cases hc'
          | some bs' =>
              obtain ⟨b, hb, hr⟩ := List.mem_flatMap.mp h
              exact List.mem_flatMap.mpr ⟨b, mem_matchEqGuard_mono hmore hc hc' b hb,
                mem_matchEqGuardsPass_mono hmore es b.1 b.2 r hr⟩

/-- At most `fuel` passes by a matcher that finds more give no fewer extensions. -/
theorem mem_matchEqGuardsFrom_mono {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {modE modE' : Bool} {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    {xs : List TermMetaId} {is : List TimeMetaId} {capped capped' : Bool}
    (hmore : MatchesMore modE capped modE' capped') :
    ∀ (fuel : Nat) (es : List (FormulaAtom Sig)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)),
      ∀ r ∈ matchEqGuardsFrom T acs modE defs n xs is capped fuel es σ ρ,
        r ∈ matchEqGuardsFrom T acs modE' defs n xs is capped' fuel es σ ρ
  | 0, _, _, _, _, h => h
  | fuel + 1, es, σ, ρ, r, h => by
      simp only [matchEqGuardsFrom, List.mem_flatMap] at h ⊢
      obtain ⟨p, hp, h⟩ := h
      refine ⟨p, mem_matchEqGuardsPass_mono hmore es σ ρ p hp, ?_⟩
      split at h
      · rename_i h1
        simpa [h1] using h
      · split at h
        · rename_i h1 h2
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          exact mem_matchEqGuardsFrom_mono hmore fuel _ _ _ r h
        · simp at h

/-- **The equation guards matched by a matcher that finds more give no fewer extensions**: one
that matches modulo the theory where the other does not, or without the cap where the other has
it (`MatchesMore`). -/
theorem mem_matchEqGuards_mono {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {modE modE' : Bool} {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    {xs : List TermMetaId} {is : List TimeMetaId} {capped capped' : Bool}
    (hmore : MatchesMore modE capped modE' capped')
    {es : List (FormulaAtom Sig)} {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)} :
    ∀ r ∈ matchEqGuards T acs modE defs n xs is capped es σ ρ,
      r ∈ matchEqGuards T acs modE' defs n xs is capped' es σ ρ :=
  mem_matchEqGuardsFrom_mono hmore _ es σ ρ

/-- **A match of the guards is a match with a matcher modulo the theory that finds more**, where
the continuation `p'` accepts what `p` accepts: the syntactic matches are the same, and every
matcher modulo the theory that `modE` finds, `modE'` finds. -/
theorem findGuardMatch_isSome_of_mono {α β : Type}
    {obs : List (GActionPattern Sig × TimeMetaId × Option (Thunk (GActionPattern Sig)))}
    {modE modE' : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → Option α}
    {p' : Bindings Sig → List (TimeMetaId × TimeMetaId) → Option β}
    (hm : ∀ G An σ, ∀ σ' ∈ modE G An σ, σ' ∈ modE' G An σ)
    (hp : ∀ σ ρ, (p σ ρ).isSome = true → (p' σ ρ).isSome = true) :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)),
      (findGuardMatch obs modE same p gs σ ρ).isSome = true →
        (findGuardMatch obs modE' same p' gs σ ρ).isSome = true
  | [], σ, ρ, h => by
      simp only [findGuardMatch] at h ⊢
      exact hp σ ρ h
  | (G, i) :: gs, σ, ρ, h => by
      simp only [findGuardMatch, List.findSome?_isSome_iff] at h ⊢
      obtain ⟨⟨A, s, An⟩, hmem, h⟩ := h
      refine ⟨(A, s, An), hmem, ?_⟩
      dsimp only at h ⊢
      split at h
      · cases h
      split
      · contradiction
      have ih := findGuardMatch_isSome_of_mono (obs := obs) (same := same) hm hp gs
      split
      · rfl
      rename_i hnone'
      split at h
      · -- the syntactic match leads to a match: so it does with `modE'`
        rename_i b hb
        obtain ⟨σ', hσ', hb⟩ := Option.bind_eq_some_iff.mp hb
        rw [hσ', Option.bind_some] at hnone'
        have := ih σ' _ (by rw [hb]; rfl)
        rw [hnone'] at this
        cases this
      · -- a match modulo the theory leads to one: `modE'` finds its matcher too
        cases An with
        | none => cases h
        | some An =>
            simp only [Option.bind_some, List.findSome?_isSome_iff] at h ⊢
            obtain ⟨σ', hσ', hs⟩ := h
            obtain ⟨hσ', hf⟩ := List.mem_filter.mp hσ'
            exact ⟨σ', List.mem_filter.mpr ⟨hm _ _ _ _ hσ', hf⟩, ih σ' _ hs⟩

end Tamalean.Core.Refutation.Search
