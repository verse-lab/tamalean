module

public import Tamalean.Engine.Search.MatchModulo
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

end Tamalean.Core.Refutation.Search
