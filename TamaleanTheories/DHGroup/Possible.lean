import TamaleanTheories.DHGroup.Normalize
import TamaleanTheories.DHGroup.Signed
import TamaleanTheories.DHGroup.NormalizeSpec
import TamaleanTheories.DHGroup.Theory
import TamaleanTheories.DHGroup.Composable
import TamaleanTheories.DHGroup.Atoms
import Mathlib.Data.List.Dedup
import Batteries.Data.List.Perm

/-!
# What the attacker can know of honest DH exponents

`poss S opn H adm t` says that the names `H` occur in the normal form `t` only as group atoms of
an exponent (never in the clear at an open position), and that every exponent layer's
coefficient vector over `H` is admissible (`adm`).  For every `adm` that accepts the zero
vector, possible arguments give a possible result at every head of Tamarin's DH theory
(`poss_top`), so possibility is closed under the attacker's constructions and the theory's
deconstructions.  With `adm1` (at most one honest coefficient, and it is `1`):

* the share law `poss_expTop_flat`: `'g'^~x` is possible for an honest `~x`;
* the key law `not_poss_tower`: a tower `('g'^e₁)^…^eₖ` whose exponents contribute at least two
  honest atoms is impossible, **under every identification of those names**, so a query need
  not split on whether two honest names are equal.

`DHCarrier` is what this needs of a carrier, proved for every `DHGroup ⊎ destructors` carrier
(`DHCarrier.ofWithDestructors`).  Everything here reads the certified normal form (`top_cert`),
so terms equal modulo the equations get the same verdict.
-/

namespace TamaleanTheories.DHGroup.Possible

open TamaleanCore TamaleanCore.Normalization TamaleanTheories.DHGroup

variable {TSig : GTermSignature} (S : Symbols TSig)
  (opn : TSig.FunSym → Nat → Nat → Bool) (H : List Nat) (adm : List Int → Bool)

/-- The coefficient vector over the honest names `H` of a group expression. -/
def hcoef (e : GTerm TSig) : List Int := H.map fun n => coef S.mult S.inv S.one (.fresh n) e

mutual
/-- `poss m t`: every honest name of `H` sits, at an open position, only as a group atom of
some exponent layer (mode `m = true` means "inside an exponent's group layer"), and every
exponent layer's coefficient vector over `H` is admissible. -/
def poss : Bool → GTerm TSig → Bool
  | m, .fresh n => m || !(H.contains n)
  | _, .const _ => true
  | m, .func f [a] => if f = S.inv then poss m a else possArgs f 1 0 [a]
  | m, .func f [a, b] =>
      if f = S.exp then poss false a && poss true b && adm (hcoef S H b)
      else if f = S.mult then poss m a && poss m b
      else possArgs f 2 0 [a, b]
  | _, .func f args => possArgs f args.length 0 args
/-- Off the DH layer: the open positions, in mode `false`. -/
def possArgs (f : TSig.FunSym) (k : Nat) : Nat → List (GTerm TSig) → Bool
  | _, [] => true
  | i, a :: as => (!opn f i k || poss false a) && possArgs f k (i + 1) as
end

variable {S opn H adm}

theorem possArgs_of_all {f : TSig.FunSym} {k : Nat} :
    ∀ (as : List (GTerm TSig)) (i : Nat), (∀ a ∈ as, poss S opn H adm false a = true) →
      possArgs S opn H adm f k i as = true
  | [], _, _ => by simp [possArgs]
  | a :: as, i, h => by
      simp only [possArgs, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨.inr (h a (by simp)), possArgs_of_all as (i + 1) (fun b hb => h b (by simp [hb]))⟩

theorem poss_mult (m : Bool) (a b : GTerm TSig) :
    poss S opn H adm m (.func S.mult [a, b]) =
      (poss S opn H adm m a && poss S opn H adm m b) := by
  simp [poss, S.exp_ne_mult.symm]

theorem poss_inv (m : Bool) (a : GTerm TSig) :
    poss S opn H adm m (.func S.inv [a]) = poss S opn H adm m a := by
  simp [poss]

theorem poss_exp (m : Bool) (b e : GTerm TSig) :
    poss S opn H adm m (.func S.exp [b, e]) =
      (poss S opn H adm false b && poss S opn H adm true e && adm (hcoef S H e)) := by
  simp [poss]

theorem poss_one (m : Bool) : poss S opn H adm m (.func S.one []) = true := by
  simp [poss, possArgs]

theorem poss_nil (m : Bool) (f : TSig.FunSym) : poss S opn H adm m (.func f []) = true := by
  simp [poss, possArgs]

/-- Off the group layer and off fresh atoms, the mode is irrelevant. -/
theorem poss_mode_atom {t : GTerm TSig} (ht : IsGAtom S.mult S.inv S.one t)
    (hnf : ∀ n, t ≠ .fresh n) (m : Bool) :
    poss S opn H adm m t = poss S opn H adm false t := by
  match t with
  | .fresh n => exact absurd rfl (hnf n)
  | .const c => simp [poss]
  | .func f [] => simp [poss_nil]
  | .func f [a] =>
      have hf : f ≠ S.inv := fun hf => ht.2.1 a (by rw [hf])
      simp [poss, hf]
  | .func f [a, b] =>
      have hf : f ≠ S.mult := fun hf => ht.1 ⟨a, b, by rw [hf]⟩
      by_cases he : f = S.exp
      · subst he; simp [poss]
      · simp [poss, he, hf]
  | .func f (a :: b :: c :: rest) => simp [poss]

/-- Mode monotonicity. -/
theorem poss_true_of_false :
    ∀ t : GTerm TSig, poss S opn H adm false t = true → poss S opn H adm true t = true := by
  intro t
  induction t using gInduction (mult := S.mult) (inv := S.inv) (one := S.one) with
  | mul a b iha ihb =>
      intro h; simp only [poss_mult, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | neg a iha => intro h; rw [poss_inv] at h ⊢; exact iha h
  | unit => intro _; exact poss_one true
  | atom t ht =>
      intro h
      by_cases hf : ∃ n, t = .fresh n
      · obtain ⟨n, rfl⟩ := hf; simp [poss]
      · push Not at hf; rwa [poss_mode_atom ht hf]

/-- `poss` reads the group layer atom by atom. -/
theorem poss_iff_atoms (m : Bool) : ∀ t : GTerm TSig,
    poss S opn H adm m t = true ↔
      ∀ v, InBag v (gflat S.mult S.inv S.one t) → poss S opn H adm m v = true := by
  intro t
  induction t using gInduction (mult := S.mult) (inv := S.inv) (one := S.one) with
  | mul a b iha ihb =>
      rw [poss_mult, gflat_mult, Bool.and_eq_true, iha, ihb]
      constructor
      · rintro ⟨ha, hb⟩ v hv
        rcases inBag_gadd hv with h | h
        · exact ha v h
        · exact hb v h
      · intro h
        refine ⟨fun v hv => h v ?_, fun v hv => h v ?_⟩
        · rcases hv with hv | hv
          · exact Or.inl (List.mem_append_left _ hv)
          · exact Or.inr (List.mem_append_left _ hv)
        · rcases hv with hv | hv
          · exact Or.inl (List.mem_append_right _ hv)
          · exact Or.inr (List.mem_append_right _ hv)
  | neg a iha =>
      rw [poss_inv, gflat_inv, iha]
      exact ⟨fun h v hv => h v hv.symm, fun h v hv => h v hv.symm⟩
  | unit => simp [gflat_one, InBag, poss_one]
  | atom t ht =>
      rw [gflat_atom ht]
      constructor
      · intro h v hv
        rcases hv with hv | hv
        · rw [List.mem_singleton.mp hv]; exact h
        · simp at hv
      · intro h; exact h t (Or.inl (List.mem_singleton_self _))

/-- A mode-`false` possible term has zero coefficient at every honest name. -/
theorem coef_zero_of_poss {t : GTerm TSig} (h : poss S opn H adm false t = true) :
    ∀ n ∈ H, coef S.mult S.inv S.one (.fresh n) t = 0 := by
  intro n hn
  have hnot : ¬ InBag (.fresh n) (gflat S.mult S.inv S.one t) := by
    intro hin
    have := (poss_iff_atoms false t).mp h _ hin
    simp [poss, hn] at this
  simp only [coef, gcoef]
  have h1 : List.count (GTerm.fresh n) (gflat S.mult S.inv S.one t).1 = 0 :=
    List.count_eq_zero.mpr (fun hm => hnot (Or.inl hm))
  have h2 : List.count (GTerm.fresh n) (gflat S.mult S.inv S.one t).2 = 0 :=
    List.count_eq_zero.mpr (fun hm => hnot (Or.inr hm))
  rw [h1, h2]; rfl

theorem hcoef_zero_of_poss {t : GTerm TSig} (h : poss S opn H adm false t = true) :
    hcoef S H t = H.map fun _ => 0 :=
  List.map_congr_left (fun n hn => coef_zero_of_poss h n hn)

/-- Multiplying an exponent by a possible term leaves its honest coefficients alone. -/
theorem hcoef_gmul_poss {e t : GTerm TSig} (ht : poss S opn H adm false t = true) :
    hcoef S H (gmul S.mult S.inv S.one e t) = hcoef S H e :=
  List.map_congr_left (fun n hn => by rw [coef_gmul, coef_zero_of_poss ht n hn, Int.add_zero])

theorem poss_gNF (m : Bool) {X : SBag TSig}
    (hat : ∀ v, InBag v X → IsGAtom S.mult S.inv S.one v)
    (h : ∀ v, InBag v X → poss S opn H adm m v = true) :
    poss S opn H adm m (gNF S.mult S.inv S.one X) = true := by
  rw [poss_iff_atoms, gflat_gNF hat]
  exact fun v hv => h v (mem_nfPair hv)

theorem poss_gmul (m : Bool) {a b : GTerm TSig} (ha : poss S opn H adm m a = true)
    (hb : poss S opn H adm m b = true) :
    poss S opn H adm m (gmul S.mult S.inv S.one a b) = true := by
  refine poss_gNF m (atoms_gadd_gflat a b) ?_
  intro v hv
  rcases inBag_gadd hv with h | h
  · exact (poss_iff_atoms m a).mp ha v h
  · exact (poss_iff_atoms m b).mp hb v h

theorem poss_ginv (m : Bool) {a : GTerm TSig} (ha : poss S opn H adm m a = true) :
    poss S opn H adm m (ginv S.mult S.inv S.one a) = true :=
  poss_gNF m (atoms_swap_gflat a) (fun v hv => (poss_iff_atoms m a).mp ha v hv.symm)

variable (hadm : adm (H.map fun _ => 0) = true)
include hadm

/-- **The exponent layer preserves possibility**, for every admissible set containing `0`. -/
theorem poss_expTop {b e : GTerm TSig} (hb : poss S opn H adm false b = true)
    (he : poss S opn H adm false e = true) :
    poss S opn H adm false
      (TamaleanTheories.DHMonoid.expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) b e)
      = true := by
  by_cases he1 : e = .func S.one []
  · subst he1; rw [TamaleanTheories.DHMonoid.expTop_one]; exact hb
  by_cases hbn : b = .func S.neutral []
  · subst hbn; rw [TamaleanTheories.DHMonoid.expTop_neutral he1]; exact poss_nil false _
  by_cases hba : TamaleanCore.Spine.IsApp S.exp b
  · obtain ⟨b', e', rfl⟩ := hba
    simp only [poss_exp, Bool.and_eq_true] at hb
    obtain ⟨⟨hb', he'⟩, hal⟩ := hb
    rw [TamaleanTheories.DHMonoid.expTop_exp he1]
    split
    · exact hb'
    · simp only [poss_exp, Bool.and_eq_true]
      exact ⟨⟨hb', poss_gmul true he' (poss_true_of_false e he)⟩,
        by rw [hcoef_gmul_poss he]; exact hal⟩
  · rw [TamaleanTheories.DHMonoid.expTop_other he1 hbn hba]
    simp only [poss_exp, Bool.and_eq_true]
    exact ⟨⟨hb, poss_true_of_false e he⟩, by rw [hcoef_zero_of_poss he]; exact hadm⟩

/-- **The theory-level law at the DH group's constructor**: possible arguments give a possible
result, at every head. -/
theorem poss_top (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ∀ a ∈ args, poss S opn H adm false a = true) :
    poss S opn H adm false (top S f args) = true := by
  match args, h with
  | [], _ => rw [top_nil]; exact poss_nil false f
  | [a], h =>
      by_cases hf : f = S.inv
      · subst hf; rw [top_inv]; exact poss_ginv false (h a (by simp))
      · rw [top_id S f [a] (by simp) (fun h' => hf h'.1)]
        simp only [poss, hf, ite_false]
        exact possArgs_of_all _ _ h
  | [a, b], h =>
      by_cases hm : f = S.mult
      · subst hm; rw [top_mult]; exact poss_gmul false (h a (by simp)) (h b (by simp))
      by_cases he : f = S.exp
      · subst he; rw [top_exp]; exact poss_expTop hadm (h a (by simp)) (h b (by simp))
      · rw [top_id S f [a, b] (by rintro ⟨hf | hf, -⟩ <;> contradiction) (by simp)]
        simp only [poss, he, hm, ite_false]
        exact possArgs_of_all _ _ h
  | a :: b :: c :: rest, h =>
      rw [top_id S f _ (by simp) (by simp)]
      simp only [poss]
      exact possArgs_of_all _ _ h

/-- **The law in ExposureLaw's shape** (normalized form): an impossible normal form at any
head had an impossible normalized argument. -/
theorem poss_norm_func (f : TSig.FunSym) (ts : List (GTerm TSig))
    (h : poss S opn H adm false (norm (top S) (.func f ts)) = false) :
    ∃ t ∈ ts, poss S opn H adm false (norm (top S) t) = false := by
  by_contra hne
  push Not at hne
  rw [norm_func, poss_top hadm f _ (fun a ha => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    simpa using hne t ht)] at h
  exact Bool.noConfusion h

end TamaleanTheories.DHGroup.Possible

namespace TamaleanTheories.DHGroup.Possible

open TamaleanCore TamaleanCore.Normalization TamaleanTheories.DHGroup

variable {Sig : GProtocolSignature}

/-! ## The carrier interface -/

/-- What the DH possibility domain needs of a carrier. -/
structure DHCarrier (T : GTheory Sig) (S : Symbols Sig.toGTermSignature) : Prop where
  dh : ∀ f, dhLayer S f = true → ∀ ts : List Sig.GTerm,
    T.normTerm (.func f ts) = top S f (ts.map T.normTerm)
  argw_not_dh : ∀ f, T.argwise f = true → dhLayer S f = false
  fresh : ∀ n, T.normTerm (.fresh n) = .fresh n
  const : ∀ c, T.normTerm (.const c) = .const c

/-- **Every `DHGroup ⊎ destructors` carrier is one.** -/
theorem DHCarrier.ofWithDestructors (S : Symbols Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : (rtheory S).Composable)
    (hd : D.DisjointFrom (rtheory S)) :
    DHCarrier (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) D hc hd)) S where
  dh := by
    intro f hf ts
    show norm (destrTop (rtheory S) D) (.func f ts) = _
    rw [norm_func, destrTop_of_none _ _ (ruleFor_of_inTheory (rtheory S) D hc hd
      (by simpa [dhLayer, rtheory] using hf))]
    rfl
  argw_not_dh := by
    intro f hf
    have : destrOpaque (rtheory S) D f = true := hf
    simp only [destrOpaque, Bool.and_eq_true] at this
    simpa [dhLayer, rtheory] using this.1
  fresh := fun _ => rfl
  const := fun _ => rfl

/-! ## The admissible set -/

/-- At most one honest coefficient is nonzero, and it is `1`. -/
def adm1 (v : List Int) : Bool :=
  v.all (fun c => c == 0 || c == 1) && (v.filter (· != 0)).length ≤ 1

theorem adm1_zero (H : List Nat) : adm1 (H.map fun _ => (0 : Int)) = true := by
  induction H with
  | nil => rfl
  | cons _ _ ih =>
      simp only [adm1, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ih ⊢
      simpa using ih

variable (S : Symbols Sig.toGTermSignature)

theorem coef_fresh_fresh (h n : Nat) :
    coef S.mult S.inv S.one (.fresh h : Sig.GTerm) (.fresh n) = if h = n then 1 else 0 := by
  rw [coef, gflat_atom (isGAtom_fresh n)]
  by_cases hhn : h = n
  · subst hhn; simp [gcoef]
  · simp [gcoef, List.count_cons, hhn]; exact fun e => hhn e.symm

/-- A single honest name is admissible, over a duplicate-free honest list. -/
theorem adm1_indicator {H : List Nat} (hnd : H.Nodup) (n : Nat) :
    adm1 (H.map fun h => if h = n then (1 : Int) else 0) = true := by
  simp only [adm1, Bool.and_eq_true, List.all_eq_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, decide_eq_true_eq]
  refine ⟨fun h _ => by by_cases hh : h = n <;> simp [hh], ?_⟩
  rw [List.filter_map, List.length_map]
  have : H.filter ((fun c : Int => c != 0) ∘ fun h => if h = n then (1 : Int) else 0) =
      H.filter (fun h => decide (h = n)) := by
    apply List.filter_congr; intro h _; by_cases hh : h = n <;> simp [hh]
  rw [this]
  have hnd' : (H.filter (fun h => decide (h = n))).Nodup := hnd.filter _
  have hsub : ∀ x ∈ H.filter (fun h => decide (h = n)), x ∈ [n] := by
    intro x hx; simp at hx; simp [hx.2]
  exact Nat.le_trans (List.subperm_of_subset hnd' hsub).length_le (by simp)

theorem adm1_fresh {H : List Nat} (hnd : H.Nodup) (n : Nat) :
    adm1 (hcoef S H (.fresh n : Sig.GTerm)) = true := by
  simp only [hcoef, coef_fresh_fresh]
  exact adm1_indicator hnd n

variable {opn : Sig.FunSym → Nat → Nat → Bool} {H : List Nat}

/-! ## The share law and the unit product -/

/-- **The share law**: a possible base that is neither an `exp` node nor `DH_neutral`, raised
to a possible-in-exponent-mode admissible exponent, is possible. -/
theorem poss_expTop_flat {adm : List Int → Bool} {b e : Sig.GTerm}
    (hb : poss S opn H adm false b = true) (hbn : b ≠ .func S.neutral [])
    (hba : ¬ Spine.IsApp S.exp b)
    (he : poss S opn H adm true e = true) (hadm : adm (hcoef S H e) = true) :
    poss S opn H adm false
      (TamaleanTheories.DHMonoid.expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) b e)
      = true := by
  by_cases he1 : e = .func S.one []
  · subst he1; rw [TamaleanTheories.DHMonoid.expTop_one]; exact hb
  rw [TamaleanTheories.DHMonoid.expTop_other he1 hbn hba, poss_exp]
  simp [hb, he, hadm]

/-- An admissible exponent times a possible one stays admissible (either order). -/
theorem unit_gmul {adm : List Int → Bool} {a b : Sig.GTerm}
    (ha : poss S opn H adm true a = true) (hadm : adm (hcoef S H a) = true)
    (hb : poss S opn H adm false b = true) :
    poss S opn H adm true (gmul S.mult S.inv S.one a b) = true ∧
      adm (hcoef S H (gmul S.mult S.inv S.one a b)) = true ∧
    poss S opn H adm true (gmul S.mult S.inv S.one b a) = true ∧
      adm (hcoef S H (gmul S.mult S.inv S.one b a)) = true := by
  have hbt := poss_true_of_false b hb
  refine ⟨poss_gmul true ha hbt, by rw [hcoef_gmul_poss hb]; exact hadm,
    poss_gmul true hbt ha, ?_⟩
  rw [gmul_comm, hcoef_gmul_poss hb]; exact hadm

/-! ## The query side: honest towers -/

/-- The metavariables of a product of metavariables. -/
def prodMetas : Sig.GTermPattern → Option (List TermMetaId)
  | .metaVar m => some [m]
  | .func f [a, b] =>
      if f = S.mult then
        match prodMetas a, prodMetas b with
        | some xs, some ys => some (xs ++ ys)
        | _, _ => none
      else none
  | _ => none

/-- `exp(…exp(c, e₁)…, e_k)` over a constant, each `eᵢ` a product of metavariables: the
constant and every exponent metavariable (a bare constant is the tower of height 0). -/
def towerMetas : Sig.GTermPattern → Option (String × List TermMetaId)
  | .concrete (.const c) => some (c, [])
  | .func f [b, e] =>
      if f = S.exp then
        match towerMetas b, prodMetas S e with
        | some (c, xs), some ys => some (c, xs ++ ys)
        | _, _ => none
      else none
  | _ => none

variable {T : GTheory Sig}

/-- The honest-name bag of a list of metavariables, as coefficients. -/
theorem prodMetas_nf (hcar : DHCarrier T S) {ρ : Sig.TermValuation} {ν : TermMetaId → Nat} :
    ∀ (p : Sig.GTermPattern) {xs : List TermMetaId}, prodMetas S p = some xs →
      (∀ m ∈ xs, T.normTerm (ρ m) = .fresh (ν m)) →
      xs ≠ [] ∧ ∀ h, coef S.mult S.inv S.one (.fresh h) (T.normTerm (p.eval ρ)) =
        ((xs.map ν).count h : Int) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro xs hx hν
      simp only [prodMetas, Option.some.injEq] at hx
      subst hx
      refine ⟨by simp, fun h => ?_⟩
      rw [GTermPattern.eval_metaVar, hν m (by simp), coef_fresh_fresh]
      by_cases hh : h = ν m <;> simp [hh, List.count_singleton, eq_comm]
  | concrete t => intro xs hx; simp [prodMetas] at hx
  | func f ps ih =>
      intro xs hx hν
      match ps, ih, hx with
      | [a, b], ih, hx =>
          simp only [prodMetas] at hx
          split_ifs at hx with hf
          split at hx
          · rename_i xa xb ha hb
            simp only [Option.some.injEq] at hx
            subst hx hf
            obtain ⟨hne, hca⟩ := ih a (by simp) ha (fun m hm => hν m (by simp [hm]))
            obtain ⟨-, hcb⟩ := ih b (by simp) hb (fun m hm => hν m (by simp [hm]))
            refine ⟨by simp [hne], fun h => ?_⟩
            rw [GTermPattern.eval_func, hcar.dh _ (by simp [dhLayer, opaqueGate]) _]
            simp only [List.map_cons, List.map_nil, top_mult, coef_gmul, hca, hcb,
              List.map_append, List.count_append]
            push_cast; rfl
          · simp at hx
      | [], _, hx => simp [prodMetas] at hx
      | [_], _, hx => simp [prodMetas] at hx
      | _ :: _ :: _ :: _, _, hx => simp [prodMetas] at hx

theorem ne_one_of_coef {E : Sig.GTerm} {h : Nat}
    (hpos : 0 < coef S.mult S.inv S.one (.fresh h) E) : E ≠ .func S.one [] := by
  rintro rfl; simp at hpos

/-- **The normal form of an honest tower**: the constant itself, or `exp(c, E)` with `E`'s
honest coefficients the multiplicities of the exponent names. -/
theorem towerMetas_nf (hcar : DHCarrier T S) {ρ : Sig.TermValuation} {ν : TermMetaId → Nat} :
    ∀ (p : Sig.GTermPattern) {c : String} {xs : List TermMetaId},
      towerMetas S p = some (c, xs) →
      (∀ m ∈ xs, T.normTerm (ρ m) = .fresh (ν m)) →
      (xs = [] ∧ T.normTerm (p.eval ρ) = .const c) ∨
      (xs ≠ [] ∧ ∃ E, T.normTerm (p.eval ρ) = .func S.exp [.const c, E] ∧
        ∀ h, coef S.mult S.inv S.one (.fresh h) E = ((xs.map ν).count h : Int)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro c xs hx; simp [towerMetas] at hx
  | concrete t =>
      intro c xs hx _
      cases t with
      | const c' =>
          simp only [towerMetas, Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact .inl ⟨rfl, by rw [GTermPattern.eval_concrete, hcar.const]⟩
      | fresh _ => simp [towerMetas] at hx
      | func _ _ => simp [towerMetas] at hx
  | func f ps ih =>
      intro c xs hx0 hν
      match ps, ih, hx0 with
      | [b, e], ih, hx =>
          simp only [towerMetas] at hx
          split_ifs at hx with hf
          split at hx
          · rename_i c₀ xs₀ ys htw hys
            subst hf
            have hexp : T.normTerm (GTerm.func S.exp [b.eval ρ, e.eval ρ]) =
                TamaleanTheories.DHMonoid.expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one)
                  (T.normTerm (b.eval ρ)) (T.normTerm (e.eval ρ)) := by
              rw [hcar.dh _ (by simp [dhLayer, opaqueGate]) _]
              simp [top_exp]
            obtain ⟨rfl, rfl⟩ : c₀ = c ∧ xs₀ ++ ys = xs := by simpa using hx
            obtain ⟨hne, hce⟩ := prodMetas_nf S hcar e hys (fun m hm => hν m (by simp [hm]))
            obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil ys hne
            have hpos : 0 < coef S.mult S.inv S.one (.fresh (ν m)) (T.normTerm (e.eval ρ)) := by
              rw [hce]; exact_mod_cast List.count_pos_iff.mpr (List.mem_map_of_mem hm)
            right
            refine ⟨by simp [hne], ?_⟩
            rw [GTermPattern.eval_func]
            simp only [List.map_cons, List.map_nil]
            rw [hexp]
            rcases ih b (by simp) htw (fun m hm => hν m (by simp [hm])) with
              ⟨rfl, hb⟩ | ⟨-, E', hE', hcE'⟩
            · -- base: the constant
              refine ⟨T.normTerm (e.eval ρ), ?_, by intro h; rw [hce]; simp⟩
              rw [hb, TamaleanTheories.DHMonoid.expTop_other
                (ne_one_of_coef S hpos) (by intro h; cases h) (by rintro ⟨_, _, h⟩; cases h)]
            · -- base: a tower
              have hprod : ∀ h, coef S.mult S.inv S.one (.fresh h)
                  (gmul S.mult S.inv S.one E' (T.normTerm (e.eval ρ))) =
                  (((xs₀ ++ ys).map ν).count h : Int) := by
                intro h; rw [coef_gmul, hcE', hce]; simp [List.count_append]
              have hpos' : 0 < coef S.mult S.inv S.one (.fresh (ν m))
                  (gmul S.mult S.inv S.one E' (T.normTerm (e.eval ρ))) := by
                rw [hprod]
                exact_mod_cast List.count_pos_iff.mpr
                  (List.mem_map_of_mem (List.mem_append_right _ hm))
              refine ⟨gmul S.mult S.inv S.one E' (T.normTerm (e.eval ρ)), ?_, hprod⟩
              rw [hE', TamaleanTheories.DHMonoid.expTop_exp (ne_one_of_coef S hpos),
                ite_eq_right (ne_one_of_coef S hpos')]
          · simp at hx
      | [], _, hx => simp [towerMetas] at hx
      | [_], _, hx => simp [towerMetas] at hx
      | _ :: _ :: _ :: _, _, hx => simp [towerMetas] at hx

theorem two_le_length_filter {l : List Nat} (hnd : l.Nodup) {p : Nat → Bool} {a b : Nat}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (hpa : p a = true) (hpb : p b = true) :
    2 ≤ (l.filter p).length := by
  have hsub : [a, b] ⊆ l.filter p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_filter.mpr ⟨ha, hpa⟩
    · exact List.mem_filter.mpr ⟨hb, hpb⟩
  have hnd2 : [a, b].Nodup := by simp [hab]
  exact (List.subperm_of_subset hnd2 hsub).length_le

/-- Two honest names with positive coefficients, or one with coefficient `≥ 2`: not `adm1`. -/
theorem not_adm1_of_counts {H : List Nat} (hnd : H.Nodup) {c : Nat → Int}
    (ns : List Nat) (hns : ∀ n ∈ ns, n ∈ H) (hk : 2 ≤ ns.length)
    (hcount : ∀ h, c h = (ns.count h : Int)) : adm1 (H.map c) = false := by
  match ns, hk with
  | a :: b :: rest, _ =>
      have ha : a ∈ H := hns a (by simp)
      have hb : b ∈ H := hns b (by simp)
      by_cases hab : a = b
      · subst hab
        have h2 : (2 : Int) ≤ c a := by
          rw [hcount]; simp [List.count_cons]; omega
        simp only [adm1, Bool.and_eq_false_iff]
        left
        rw [List.all_eq_false]
        exact ⟨c a, List.mem_map_of_mem ha, by simp; omega⟩
      · have hca : c a ≠ 0 := by rw [hcount]; simp [List.count_cons]; omega
        have hcb : c b ≠ 0 := by
          rw [hcount]
          have : 0 < (a :: b :: rest).count b := List.count_pos_iff.mpr (by simp)
          omega
        have hlen : 2 ≤ ((H.map c).filter (· != 0)).length := by
          rw [List.filter_map, List.length_map]
          exact two_le_length_filter hnd ha hb hab (by simpa using hca) (by simpa using hcb)
        simp only [adm1, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        right; omega

/-- **The honest key is impossible**, under every identification of its names: a tower over
a constant whose exponent names (at least two, all honest) are pinned to fresh names. -/
theorem not_poss_tower (hcar : DHCarrier T S) {ρ : Sig.TermValuation} {ν : TermMetaId → Nat}
    {p : Sig.GTermPattern} {c : String} {xs : List TermMetaId}
    (htw : towerMetas S p = some (c, xs)) (hk : 2 ≤ xs.length)
    (hν : ∀ m ∈ xs, T.normTerm (ρ m) = .fresh (ν m)) :
    poss S opn (xs.map ν).dedup adm1 false (T.normTerm (p.eval ρ)) = false := by
  rcases towerMetas_nf S hcar p htw hν with ⟨rfl, -⟩ | ⟨-, E, hE, hcE⟩
  · simp at hk
  rw [hE, poss_exp]
  simp only [Bool.and_eq_false_iff]
  right
  unfold hcoef
  exact not_adm1_of_counts (List.nodup_dedup _) (xs.map ν)
    (fun n hn => List.mem_dedup.mpr hn) (by simpa using hk) hcE

end TamaleanTheories.DHGroup.Possible
