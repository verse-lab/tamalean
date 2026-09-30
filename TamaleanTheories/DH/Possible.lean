import TamaleanTheories.DH.Theory
import TamaleanCore.Theory.SpineSpec
import TamaleanCore.Theory.DestructorLayer

/-!
# What the attacker can know of honest exponents, over the exponent-commutation fragment

The counterpart of `TamaleanTheories.DHGroup.Possible` for the fragment `DH.theory`, whose only
equation is `(b^x)^y = (b^y)^x`.  A normal form is a tower `b^e₁^…^eₖ` whose base `b` is not
an `exp` application and whose exponents are sorted; nothing collapses, since the fragment has
no `mult`, `inv` or `one`.

`poss exp opn H t` says that the names `H` occur in `t` only as exponents of towers, at most
one per tower, and never in the clear at an open position (`opn`, as in the DH group's
analysis).  Possible arguments give a possible result at every head (`poss_top`), so
possibility is closed under the attacker's constructions and the theory's deconstructions.
Two laws make it useful:

* the share law `poss_share`: `b^~x` is possible for a possible base `b` that is not a tower,
  whatever `~x` is;
* the key law `not_poss_tower`: a tower over a constant with at least two exponents, all
  honest names, is impossible, **under every identification of those names**:
  `('g'^~x)^~x` is as secret as `('g'^~y)^~x`.

`TowerCarrier` is what this needs of a carrier, proved for every carrier made of the fragment
and a model's destructor equations (`TowerCarrier.ofWithDestructors`).
-/

namespace TamaleanTheories.DH.Possible

open TamaleanCore TamaleanCore.Spine TamaleanCore.Sorted TamaleanCore.Normalization

variable {TSig : GTermSignature} (exp : TSig.FunSym) (opn : TSig.FunSym → Nat → Nat → Bool)
  (H : List Nat)

/-- `e` is one of the honest names `H`. -/
def honest : GTerm TSig → Bool
  | .fresh n => H.contains n
  | _ => false

/-- The number of honest names among the exponents of the top `exp`-spine. -/
def hcount (t : GTerm TSig) : Nat := (spineOf exp t).2.countP (honest H)

mutual
/-- `poss t`: every honest name of `H` sits in `t` as an exponent of a tower that has no other
honest exponent, or at a position that is not open. -/
def poss : GTerm TSig → Bool
  | .fresh n => !H.contains n
  | .const _ => true
  | .func f [b, e] =>
      if f = exp then
        poss b && (honest H e || poss e) && decide (hcount exp H (.func f [b, e]) ≤ 1)
      else possArgs f 2 0 [b, e]
  | .func f args => possArgs f args.length 0 args
/-- Off the tower layer: the open positions. -/
def possArgs (f : TSig.FunSym) (k : Nat) : Nat → List (GTerm TSig) → Bool
  | _, [] => true
  | i, a :: as => (!opn f i k || poss a) && possArgs f k (i + 1) as
end

variable {exp opn H}

theorem possArgs_of_all {f : TSig.FunSym} {k : Nat} :
    ∀ (as : List (GTerm TSig)) (i : Nat), (∀ a ∈ as, poss exp opn H a = true) →
      possArgs exp opn H f k i as = true
  | [], _, _ => by simp [possArgs]
  | a :: as, i, h => by
      simp only [possArgs, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨.inr (h a (by simp)), possArgs_of_all as (i + 1) (fun b hb => h b (by simp [hb]))⟩

theorem possArgs_iff (f : TSig.FunSym) (k : Nat) :
    ∀ (as : List (GTerm TSig)) (i : Nat), possArgs exp opn H f k i as = true ↔
      ∀ j a, as[j]? = some a → opn f (i + j) k = true → poss exp opn H a = true
  | [], i => by simp [possArgs]
  | a :: as, i => by
      rw [possArgs, Bool.and_eq_true, possArgs_iff f k as (i + 1)]
      constructor
      · rintro ⟨h0, hs⟩ j b hb hopn
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb
            simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h0
            rcases h0 with h0 | h0
            · rw [Nat.add_zero, h0] at hopn; cases hopn
            · exact h0
        | succ j =>
            simp only [List.getElem?_cons_succ] at hb
            exact hs j b hb (by rw [Nat.add_right_comm, Nat.add_assoc]; exact hopn)
      · intro h
        refine ⟨?_, fun j b hb hopn => h (j + 1) b (by simpa using hb)
          (by rw [← Nat.add_assoc, Nat.add_right_comm]; exact hopn)⟩
        cases hk : opn f i k
        · simp
        · simp [h 0 a rfl (by simpa using hk)]

theorem poss_exp (b e : GTerm TSig) :
    poss exp opn H (.func exp [b, e]) =
      (poss exp opn H b && (honest H e || poss exp opn H e) &&
        decide (hcount exp H (.func exp [b, e]) ≤ 1)) := by
  simp [poss]

/-- Away from `exp`, and at `exp` with an arity other than two, `poss` reads the open
positions. -/
theorem poss_off {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h : ¬ (f = exp ∧ args.length = 2)) :
    poss exp opn H (.func f args) = possArgs exp opn H f args.length 0 args := by
  match args with
  | [] => simp [poss]
  | [a] => simp [poss]
  | [a, b] =>
      have hf : f ≠ exp := fun hf => h ⟨hf, rfl⟩
      simp [poss, hf]
  | a :: b :: c :: rest => simp [poss]

theorem honest_eq_false {e : GTerm TSig} (h : poss exp opn H e = true) : honest H e = false := by
  cases e with
  | fresh n => simpa [poss, honest] using h
  | const _ => rfl
  | func _ _ => rfl

theorem poss_const (c : String) : poss exp opn H (.const c : GTerm TSig) = true := by
  simp [poss]

theorem poss_of_isConst {t : GTerm TSig} (h : t.IsConst) : poss exp opn H t = true := by
  cases t with
  | const c => exact poss_const c
  | fresh _ => exact h.elim
  | func _ _ => exact h.elim

/-! ## Towers -/

theorem hcount_rebuild {base : GTerm TSig} (hb : ¬ IsApp exp base) (es : List (GTerm TSig)) :
    hcount exp H (rebuild exp base es) = es.countP (honest H) := by
  simp [hcount, spineOf_rebuild exp hb]

private theorem bool_tower (a b x : Bool) (c d : Nat) :
    (a && b && decide (c ≤ 1) && x && decide (c + d ≤ 1)) =
      (a && (b && x) && decide (c + d ≤ 1)) := by
  by_cases h : c + d ≤ 1
  · have : c ≤ 1 := by omega
    cases a <;> cases b <;> cases x <;> simp [h, this]
  · cases a <;> cases b <;> cases x <;> simp [h]

/-- **`poss` of a tower**, read off its base and its exponents. -/
theorem poss_rebuild {base : GTerm TSig} (hb : ¬ IsApp exp base) :
    ∀ es : List (GTerm TSig), poss exp opn H (rebuild exp base es) =
      (poss exp opn H base && es.all (fun e => honest H e || poss exp opn H e) &&
        decide (es.countP (honest H) ≤ 1)) := by
  refine snocRec (by simp) ?_
  intro es e ih
  rw [rebuild_append_one, poss_exp, ← rebuild_append_one, hcount_rebuild hb, ih,
    List.all_append, List.countP_append]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  exact bool_tower _ _ _ _ _

/-- The spine of `b`, read back. -/
theorem poss_spine (b : GTerm TSig) :
    poss exp opn H b = (poss exp opn H (spineOf exp b).1 &&
      (spineOf exp b).2.all (fun e => honest H e || poss exp opn H e) &&
        decide ((spineOf exp b).2.countP (honest H) ≤ 1)) := by
  conv_lhs => rw [← rebuild_spineOf exp b]
  exact poss_rebuild (spineOf_fst_not_expApp exp b) _

/-- **Raising a possible term to a possible exponent is possible.** -/
theorem poss_canonTop {b e : GTerm TSig} (hb : poss exp opn H b = true)
    (he : poss exp opn H e = true) :
    poss exp opn H (canonTop exp (.func exp [b, e])) = true := by
  rw [canonTop_exp, poss_rebuild (spineOf_fst_not_expApp exp b)]
  have hb' := hb
  rw [poss_spine] at hb'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb' ⊢
  obtain ⟨⟨hbase, hall⟩, hcnt⟩ := hb'
  have hperm := perm_sortedInsert e (spineOf exp b).2
  refine ⟨⟨hbase, fun x hx => ?_⟩, ?_⟩
  · rcases List.mem_cons.mp (hperm.mem_iff.mp hx) with rfl | hx
    · simp [he]
    · exact hall x hx
  · rw [hperm.countP_eq, List.countP_cons, honest_eq_false he]
    simpa using hcnt

/-- **The share law**: a possible base that is not a tower, raised to any fresh name. -/
theorem poss_share {b : GTerm TSig} (hb : poss exp opn H b = true) (hba : ¬ IsApp exp b)
    (n : Nat) : poss exp opn H (canonTop exp (.func exp [b, .fresh n])) = true := by
  rw [canonTop_exp, spineOf_of_not_expApp exp hba]
  show poss exp opn H (rebuild exp b [.fresh n]) = true
  rw [poss_rebuild hba]
  simp [hb, honest, poss]
  split <;> omega

/-- **The law at every head**: possible arguments give a possible result. -/
theorem poss_towerTop (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ∀ a ∈ args, poss exp opn H a = true) :
    poss exp opn H (towerTop exp f args) = true := by
  show poss exp opn H (canonTop exp (.func f args)) = true
  by_cases hfa : f = exp ∧ args.length = 2
  · obtain ⟨rfl, hlen⟩ := hfa
    match args, hlen, h with
    | [b, e], _, h => exact poss_canonTop (h b (by simp)) (h e (by simp))
  · rw [canonTop_id exp f args hfa, poss_off hfa]
    exact possArgs_of_all _ _ h

/-! ## Honest towers -/

/-- `exp(…exp(c, x₁)…, x_k)` over a constant, each exponent a metavariable: the constant and
the exponent metavariables (a bare constant is the tower of height 0). -/
def towerMetas (exp : TSig.FunSym) : GTermPattern TSig → Option (String × List TermMetaId)
  | .concrete (.const c) => some (c, [])
  | .func f [b, .metaVar m] =>
      if f = exp then (towerMetas exp b).map fun (c, xs) => (c, xs ++ [m]) else none
  | _ => none

end TamaleanTheories.DH.Possible

namespace TamaleanTheories.DH.Possible

open TamaleanCore TamaleanCore.Spine TamaleanCore.Sorted TamaleanCore.Normalization

variable {Sig : GProtocolSignature}

/-- What the analysis needs of a carrier: at `exp` it is the fragment's tower normalizer, it
is argument-wise only away from `exp`, and it fixes atoms. -/
structure TowerCarrier (T : GTheory Sig) (exp : Sig.FunSym) : Prop where
  exp_norm : ∀ ts : List Sig.GTerm,
    T.normTerm (.func exp ts) = canonTop exp (.func exp (ts.map T.normTerm))
  argw_ne : ∀ f, T.argwise f = true → f ≠ exp
  fresh : ∀ n, T.normTerm (.fresh n) = .fresh n
  const : ∀ c, T.normTerm (.const c) = .const c

/-- **Every carrier made of the fragment and destructor equations is one.** -/
theorem TowerCarrier.ofWithDestructors (exp : Sig.FunSym)
    (D : DestructorRules Sig.toGTermSignature)
    (hc : (RTheory.ofAC (AC.towerSpec₁ exp)).Composable)
    (hd : D.DisjointFrom (RTheory.ofAC (AC.towerSpec₁ exp))) :
    TowerCarrier (GTheory.ofRTheory
      (RTheory.withDestructors (RTheory.ofAC (AC.towerSpec₁ exp)) D hc hd)) exp where
  exp_norm := by
    intro ts
    have hop : (RTheory.ofAC (AC.towerSpec₁ exp)).isOpaque exp = false := by
      simp [RTheory.ofAC, AC.declFor_towerSpec₁_self]
    show norm (destrTop (RTheory.ofAC (AC.towerSpec₁ exp)) D) (.func exp ts) = _
    rw [norm_func, destrTop_of_none _ _ (ruleFor_of_inTheory _ D hd hop)]
    show AC.acTop (AC.towerSpec₁ exp) exp _ = _
    rw [AC.acTop_towerSpec₁]
    rfl
  argw_ne := by
    intro f hf hfe
    have : destrOpaque (RTheory.ofAC (AC.towerSpec₁ exp)) D f = true := hf
    rw [hfe] at this
    simp [destrOpaque, RTheory.ofAC, AC.declFor_towerSpec₁_self] at this
  fresh := fun _ => rfl
  const := fun _ => rfl

variable {T : GTheory Sig} {exp : Sig.FunSym} {opn : Sig.FunSym → Nat → Nat → Bool}
  {H : List Nat}

/-- **The normal form of an honest tower**: the constant raised to a permutation of the
exponents' values. -/
theorem towerMetas_nf (hcar : TowerCarrier T exp) {ρ : Sig.TermValuation}
    {ν : TermMetaId → Nat} :
    ∀ (p : Sig.GTermPattern) {c : String} {xs : List TermMetaId},
      towerMetas exp p = some (c, xs) →
      (∀ m ∈ xs, T.normTerm (ρ m) = .fresh (ν m)) →
      ∃ l, T.normTerm (p.eval ρ) = rebuild exp (.const c) l ∧
        l.Perm (xs.map fun m => (.fresh (ν m) : Sig.GTerm)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro c xs hx; simp [towerMetas] at hx
  | concrete t =>
      intro c xs hx _
      cases t with
      | const c' =>
          simp only [towerMetas, Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact ⟨[], by rw [GTermPattern.eval_concrete, hcar.const, rebuild_nil], by simp⟩
      | fresh _ => simp [towerMetas] at hx
      | func _ _ => simp [towerMetas] at hx
  | func f ps ih =>
      intro c xs hx0 hν
      match ps, ih, hx0 with
      | [b, .metaVar m], ih, hx =>
          simp only [towerMetas] at hx
          split_ifs at hx with hf
          have hfe : exp = f := hf.symm
          subst hfe
          cases htw : towerMetas exp b with
          | none => simp [htw] at hx
          | some cxs =>
              obtain ⟨c₀, xs₀⟩ := cxs
              simp [htw] at hx
              obtain ⟨rfl, rfl⟩ := hx
              obtain ⟨l, hl, hperm⟩ := ih b (by simp) htw (fun m' hm' => hν m' (by simp [hm']))
              have hm : T.normTerm (ρ m) = .fresh (ν m) := hν m (by simp)
              refine ⟨sortedInsert (.fresh (ν m)) l, ?_, ?_⟩
              · rw [GTermPattern.eval_func, hcar.exp_norm]
                simp only [List.map_cons, List.map_nil, GTermPattern.eval_metaVar, hl, hm]
                rw [canonTop_exp, spineOf_rebuild exp (not_expApp_const c₀)]
              · refine (perm_sortedInsert _ l).trans ?_
                rw [List.map_append, List.map_singleton]
                exact ((hperm.cons _).trans (List.perm_append_singleton _ _).symm)
      | [], _, hx => simp [towerMetas] at hx
      | [_], _, hx => simp [towerMetas] at hx
      | [_, .concrete _], _, hx => simp [towerMetas] at hx
      | [_, .func _ _], _, hx => simp [towerMetas] at hx
      | _ :: _ :: _ :: _, _, hx => simp [towerMetas] at hx

/-- **The honest key is impossible**, under every identification of its names: a tower over a
constant whose exponents (at least two) are pinned to names of `H`. -/
theorem not_poss_tower (hcar : TowerCarrier T exp) {ρ : Sig.TermValuation}
    {ν : TermMetaId → Nat} {p : Sig.GTermPattern} {c : String} {xs : List TermMetaId}
    (htw : towerMetas exp p = some (c, xs)) (hk : 2 ≤ xs.length)
    (hν : ∀ m ∈ xs, T.normTerm (ρ m) = .fresh (ν m)) (hH : ∀ m ∈ xs, ν m ∈ H) :
    poss exp opn H (T.normTerm (p.eval ρ)) = false := by
  obtain ⟨l, hl, hperm⟩ := towerMetas_nf hcar p htw hν
  rw [hl, poss_rebuild (not_expApp_const c)]
  have hcount : l.countP (honest H) = xs.length := by
    rw [hperm.countP_eq, List.countP_map]
    exact List.countP_eq_length.mpr fun m hm => by simpa [honest] using hH m hm
  simp only [hcount, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
  right; omega

end TamaleanTheories.DH.Possible
