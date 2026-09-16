import Mathlib.Data.List.Basic
import TamaleanCore.DHNormalize
import TamaleanCore.NormalizationSpec

/-!
# The DH normalizer, against the specification

`DHNormalize.lean` computes a normal form for exponent commutativity;
`NormalizationSpec.lean` says what a normal form has to be.  This file discharges the
obligation, and so answers what `dhNorm` *is*:

    dhNorm exp s = dhNorm exp t  ↔  s ≈ t  modulo  exp(exp(b, x), y) = exp(exp(b, y), x)

(`dhNorm_isNormalizingFor`), from which `decEquationalEq` gives a decision procedure for
the theory (`decDhEq`).  This is the step Bob DyLean's `NormalizationMetaTheory.lean`
sets up and never takes: it proves the two theorems and never instantiates
`NormConstructorGood` for `dh` or anything else.

This is intentionally the DH fragment represented by the current protocol signature,
not Tamarin's full `diffie-hellman` algebra: it has a designated binary `exp` symbol
and the commutation equation above, but introduces no exponent multiplication,
inverse, unit, or their associated equations.  Any other function symbols are opaque
to `dhNorm`.

Four independent pieces, in the order they are consumed:

* `§1` — the term order really is a total order: `cmp_eq_iff`, `cmp_swap`,
  `le_total`/`le_antisymm`/`le_trans`.  `funIdx_inj` is what makes `cmp_eq_iff`'s
  forward direction go through in the `func`/`func` case, and hence `le_antisymm` —
  this is the part that a `funName` comparison could not supply.
* `Insert` — `sortedInsert` commutes, for *any* list (sortedness is not needed).
  It needs the order total, antisymmetric and transitive; the mixed case genuinely
  needs transitivity.
* `Spine` — the `spineOf`/`rebuild` algebra, and `Good.implies_eq`: reordering a
  tower's exponents is a chain of instances of the one equation.  No order facts.
* `Fix` — `dhNorm = norm dhTop`, and `Good.normalizes`.  The invariant that makes it
  work is `Canon`: a structural predicate satisfied by every output of `norm`, hence by
  every fixed point, which is how "a normalized base has a sorted spine" is *proved*
  rather than assumed.

`§5` supplies the remaining condition, `Good.eq_implies` — the one the ordering fix was
for: both sides of the equation normalize to the same tower because `spineOf` undoes
`rebuild` and the two insertions commute.

`GTheory.dh` is the operational installation of this certified normalizer.  Once a
registry selects it, rule premises, labels, conclusions, state/trace queries, formula
equality, and checker constraints are evaluated through the DH normal form; the
remaining membership and equality tests are syntactic.  `clashDH` supplies the
corresponding sound non-coincidence test.

Syntactic pattern matching is not itself made modulo DH:
`Determinacy.eval_determines` is *false* for a non-trivial theory.  Reductions that
depend on recovering a valuation from such a match remain guarded, while theory-aware
paths compare normalized evaluations or generate normalized argument equations.
-/


/-! ## §1 The term order is a total order -/

/-!
# The structural term order of `DHNormalize` is a genuine total order

`cmp` / `le` from `TamaleanCore/DHNormalize.lean` are shown here to be a decidable
linear order on ground terms: `cmp` is antisymmetric (`cmp_swap`), identifies exactly
equal terms (`cmp_eq_iff`) and is transitive (`cmp_lt_trans`), so `le` is reflexive,
total, antisymmetric and transitive.  These are what makes `sortedInsert` produce a
canonical exponent list, hence what makes `dhNorm` a normal form.
-/

namespace TamaleanCore.DH

open TamaleanCore

variable {TSig : GTermSignature}

/-! ## `funIdx` is injective -/

/-- A symbol's position in the (complete) enumeration determines the symbol. -/
theorem funIdx_inj {f g : TSig.FunSym} (h : funIdx TSig f = funIdx TSig g) : f = g :=
  (List.idxOf_inj (l := TSig.funSymbols) (TSig.funSymbols_complete f)).mp h

/-! ## `cmp` identifies exactly the equal terms -/

theorem cmpList_eq_iff_aux (as : List (GTerm TSig))
    (h : ∀ a ∈ as, ∀ b, cmp a b = .eq ↔ a = b) :
    ∀ bs, cmpList as bs = .eq ↔ as = bs := by
  induction as with
  | nil => intro bs; cases bs <;> simp [cmpList]
  | cons a as ih =>
    intro bs
    cases bs with
    | nil => simp [cmpList]
    | cons b bs =>
      have hab := h a (by simp) b
      have ih' := ih (fun x hx => h x (by simp [hx])) bs
      simp only [cmpList, List.cons.injEq]
      cases hc : cmp a b with
      | lt => simp [Ordering.then]; intro hh; exact absurd (hab.mpr hh) (by simp [hc])
      | gt => simp [Ordering.then]; intro hh; exact absurd (hab.mpr hh) (by simp [hc])
      | eq => simp [Ordering.then, ih', hab.mp hc]

/-- `cmp` returns `.eq` exactly on equal terms. -/
theorem cmp_eq_iff (a : GTerm TSig) : ∀ b, cmp a b = .eq ↔ a = b := by
  induction a using GTerm.inductionOn with
  | fresh n => intro b; cases b <;> simp [cmp, Std.LawfulEqCmp.compare_eq_iff_eq]
  | const s => intro b; cases b <;> simp [cmp, Std.LawfulEqCmp.compare_eq_iff_eq]
  | func f args ih =>
    intro b
    cases b with
    | fresh m => simp [cmp]
    | const s => simp [cmp]
    | func g bs =>
      have hl := cmpList_eq_iff_aux args ih bs
      simp only [cmp, GTerm.func.injEq]
      cases hc : compare (funIdx TSig f) (funIdx TSig g) with
      | lt => simp [Ordering.then]; rintro rfl _; simp at hc
      | gt => simp [Ordering.then]; rintro rfl _; simp at hc
      | eq =>
        have : f = g := funIdx_inj (Std.LawfulEqCmp.compare_eq_iff_eq.mp hc)
        simp [Ordering.then, hl, this]

/-- The list companion of `cmp_eq_iff`. -/
theorem cmpList_eq_iff (as bs : List (GTerm TSig)) : cmpList as bs = .eq ↔ as = bs :=
  cmpList_eq_iff_aux as (fun a _ => cmp_eq_iff a) bs

/-! ## `cmp` is antisymmetric: swapping the arguments swaps the verdict -/

theorem then_swap (o₁ o₂ : Ordering) :
    (o₁.then o₂).swap = o₁.swap.then o₂.swap := by cases o₁ <;> rfl

theorem cmpList_swap_aux (as : List (GTerm TSig))
    (h : ∀ a ∈ as, ∀ b, cmp b a = (cmp a b).swap) :
    ∀ bs, cmpList bs as = (cmpList as bs).swap := by
  induction as with
  | nil => intro bs; cases bs <;> simp [cmpList]
  | cons a as ih =>
    intro bs
    cases bs with
    | nil => simp [cmpList]
    | cons b bs =>
      have hab := h a (by simp) b
      have ih' := ih (fun x hx => h x (by simp [hx])) bs
      simp only [cmpList, hab, ih', then_swap]

theorem cmp_swap (a : GTerm TSig) : ∀ b, cmp b a = (cmp a b).swap := by
  induction a using GTerm.inductionOn with
  | fresh n =>
    intro b
    cases b with
    | fresh m => simp only [cmp]; exact Std.OrientedCmp.eq_swap
    | const s => simp [cmp]
    | func g bs => simp [cmp]
  | const s =>
    intro b
    cases b with
    | fresh m => simp [cmp]
    | const s' => simp only [cmp]; exact Std.OrientedCmp.eq_swap
    | func g bs => simp [cmp]
  | func f args ih =>
    intro b
    cases b with
    | fresh m => simp [cmp]
    | const s => simp [cmp]
    | func g bs =>
      simp only [cmp]
      rw [cmpList_swap_aux args ih bs, then_swap,
        Std.OrientedCmp.eq_swap (cmp := compare (α := Nat))
          (a := funIdx TSig g) (b := funIdx TSig f)]

theorem cmpList_swap (as bs : List (GTerm TSig)) : cmpList bs as = (cmpList as bs).swap :=
  cmpList_swap_aux as (fun a _ => cmp_swap a) bs


/-! ## `cmp` is transitive -/

theorem cmpList_lt_trans_aux (as : List (GTerm TSig))
    (h : ∀ x ∈ as, ∀ b c, cmp x b = .lt → cmp b c = .lt → cmp x c = .lt) :
    ∀ bs cs, cmpList as bs = .lt → cmpList bs cs = .lt → cmpList as cs = .lt := by
  induction as with
  | nil =>
    intro bs cs h₁ h₂
    cases bs with
    | nil => simp [cmpList] at h₁
    | cons b bs =>
      cases cs with
      | nil => simp [cmpList] at h₂
      | cons c cs => simp [cmpList]
  | cons a as ih =>
    intro bs cs h₁ h₂
    cases bs with
    | nil => simp [cmpList] at h₁
    | cons b bs =>
      cases cs with
      | nil => simp [cmpList] at h₂
      | cons c cs =>
        simp only [cmpList] at h₁ h₂ ⊢
        have hhd := h a (by simp)
        have ih' := ih (fun x hx => h x (by simp [hx]))
        cases hab : cmp a b with
        | gt => rw [hab] at h₁; simp [Ordering.then] at h₁
        | lt =>
          have hac : cmp a c = .lt := by
            cases hbc : cmp b c with
            | lt => exact hhd b c hab hbc
            | eq => rw [← (cmp_eq_iff b c).mp hbc]; exact hab
            | gt => rw [hbc] at h₂; simp [Ordering.then] at h₂
          simp [hac, Ordering.then]
        | eq =>
          have hab' : a = b := (cmp_eq_iff a b).mp hab
          subst hab'
          rw [hab] at h₁; simp only [Ordering.then] at h₁
          cases hbc : cmp a c with
          | lt => simp [Ordering.then]
          | gt => rw [hbc] at h₂; simp [Ordering.then] at h₂
          | eq =>
            have : a = c := (cmp_eq_iff a c).mp hbc
            subst this
            rw [hbc] at h₂; simp only [Ordering.then] at h₂
            simp only [Ordering.then]
            exact ih' _ _ h₁ h₂


/-- `cmp` is transitive on the strict part. -/
theorem cmp_lt_trans (a : GTerm TSig) :
    ∀ b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt := by
  induction a using GTerm.inductionOn with
  | fresh n =>
    intro b c h₁ h₂
    cases c with
    | const s => simp [cmp]
    | func g cs => simp [cmp]
    | fresh k =>
      cases b with
      | fresh m =>
        simp only [cmp] at h₁ h₂ ⊢
        exact Std.TransCmp.lt_trans h₁ h₂
      | const s => simp [cmp] at h₂
      | func g bs => simp [cmp] at h₂
  | const s =>
    intro b c h₁ h₂
    cases c with
    | func g cs => simp [cmp]
    | fresh k =>
      cases b with
      | fresh m => simp [cmp] at h₁
      | const s' => simp [cmp] at h₂
      | func g bs => simp [cmp] at h₂
    | const s'' =>
      cases b with
      | fresh m => simp [cmp] at h₁
      | func g bs => simp [cmp] at h₂
      | const s' =>
        simp only [cmp] at h₁ h₂ ⊢
        exact Std.TransCmp.lt_trans h₁ h₂
  | func f args ih =>
    intro b c h₁ h₂
    cases c with
    | fresh k =>
      cases b with
      | fresh m => simp [cmp] at h₁
      | const s => simp [cmp] at h₁
      | func g bs => simp [cmp] at h₂
    | const s =>
      cases b with
      | fresh m => simp [cmp] at h₁
      | const s' => simp [cmp] at h₁
      | func g bs => simp [cmp] at h₂
    | func h cs =>
      cases b with
      | fresh m => simp [cmp] at h₁
      | const s => simp [cmp] at h₁
      | func g bs =>
        simp only [cmp] at h₁ h₂ ⊢
        cases hfg : compare (funIdx TSig f) (funIdx TSig g) with
        | gt => rw [hfg] at h₁; simp [Ordering.then] at h₁
        | lt =>
          cases hgh : compare (funIdx TSig g) (funIdx TSig h) with
          | gt => rw [hgh] at h₂; simp [Ordering.then] at h₂
          | lt =>
            rw [Std.TransCmp.lt_trans hfg hgh]; simp [Ordering.then]
          | eq =>
            have : funIdx TSig g = funIdx TSig h := Std.LawfulEqCmp.compare_eq_iff_eq.mp hgh
            rw [← this, hfg]; simp [Ordering.then]
        | eq =>
          have hfg' : funIdx TSig f = funIdx TSig g := Std.LawfulEqCmp.compare_eq_iff_eq.mp hfg
          rw [hfg] at h₁; simp only [Ordering.then] at h₁
          cases hgh : compare (funIdx TSig g) (funIdx TSig h) with
          | gt => rw [hgh] at h₂; simp [Ordering.then] at h₂
          | lt => rw [hfg', hgh]; simp [Ordering.then]
          | eq =>
            rw [hfg', hgh]; simp only [Ordering.then]
            rw [hgh] at h₂; simp only [Ordering.then] at h₂
            exact cmpList_lt_trans_aux args ih bs cs h₁ h₂

/-- The list companion of `cmp_lt_trans`. -/
theorem cmpList_lt_trans (as bs cs : List (GTerm TSig))
    (h₁ : cmpList as bs = .lt) (h₂ : cmpList bs cs = .lt) : cmpList as cs = .lt :=
  cmpList_lt_trans_aux as (fun a _ => cmp_lt_trans a) bs cs h₁ h₂

/-! ## `le` is a total order -/

/-- `le` is reflexive. -/
theorem le_refl (a : GTerm TSig) : le a a = true := by
  simp [le, (cmp_eq_iff a a).mpr rfl]

/-- `le` is total: any two ground terms are comparable. -/
theorem le_total (a b : GTerm TSig) : le a b = true ∨ le b a = true := by
  have h := cmp_swap a b
  cases hc : cmp a b with
  | lt => exact Or.inl (by simp [le, hc])
  | eq => exact Or.inl (by simp [le, hc])
  | gt => rw [hc] at h; exact Or.inr (by simp [le, h])

/-- `le` is antisymmetric.  This is where `funIdx_inj` matters: without it two distinct
symbols could compare `.eq` and two distinct terms would be mutually `le`. -/
theorem le_antisymm {a b : GTerm TSig} (h₁ : le a b = true) (h₂ : le b a = true) : a = b := by
  have h := cmp_swap a b
  cases hc : cmp a b with
  | eq => exact (cmp_eq_iff a b).mp hc
  | lt => rw [hc] at h; simp [le, h] at h₂
  | gt => simp [le, hc] at h₁

/-- `le` is transitive. -/
theorem le_trans {a b c : GTerm TSig} (h₁ : le a b = true) (h₂ : le b c = true) :
    le a c = true := by
  simp only [le, bne_iff_ne, ne_eq] at h₁ h₂ ⊢
  cases hab : cmp a b with
  | gt => exact absurd hab h₁
  | eq => rw [(cmp_eq_iff a b).mp hab]; exact h₂
  | lt =>
    cases hbc : cmp b c with
    | gt => exact absurd hbc h₂
    | eq => rw [← (cmp_eq_iff b c).mp hbc, hab]; simp
    | lt => rw [cmp_lt_trans a b c hab hbc]; simp

end TamaleanCore.DH

/-! ## The shared target's definitions (group A does not use them, but they fix the
statement of the theory this order serves). -/

/-! ## §2 Sorted insertion commutes -/

/-!
# Group B: `sortedInsert` commutes (plus length / membership)

All order facts are taken as explicit hypotheses so this file is independent of
the concrete `le`/`cmp` on `GTerm`.
-/

open TamaleanCore TamaleanCore.DH TamaleanCore.Normalization

namespace TamaleanCore.DH.Insert

variable {TSig : GTermSignature}

/-! ## Shared target definitions (each group carries its own copy) -/

def dhEq {TSig : GTermSignature} (exp : TSig.FunSym) : Equations TSig :=
  [(.func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩],
    .func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨1⟩])]

def dhTop {TSig : GTermSignature} (exp : TSig.FunSym) : NormConstructor TSig :=
  fun f args => canonTop exp (.func f args)

/-! ## Basic structural facts about `sortedInsert` -/

@[simp] theorem sortedInsert_nil (x : GTerm TSig) :
    sortedInsert x ([] : List (GTerm TSig)) = [x] := rfl

theorem sortedInsert_cons (x c : GTerm TSig) (cs : List (GTerm TSig)) :
    sortedInsert x (c :: cs) =
      if le x c then x :: c :: cs else c :: sortedInsert x cs := rfl

theorem sortedInsert_length (x : GTerm TSig) (l : List (GTerm TSig)) :
    (sortedInsert x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
      by_cases h : le x c <;> simp [sortedInsert_cons, h, ih]

theorem mem_sortedInsert {a x : GTerm TSig} {l : List (GTerm TSig)} :
    a ∈ sortedInsert x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp
  | cons c cs ih =>
      by_cases h : le x c
      · simp [sortedInsert_cons, h]
      · simp only [sortedInsert_cons, if_neg h, List.mem_cons, ih]
        exact or_left_comm

/-! ## Commutativity of insertion -/

section Order

variable (hTotal : ∀ a b : GTerm TSig, le a b = true ∨ le b a = true)
variable (hAnti : ∀ {a b : GTerm TSig}, le a b = true → le b a = true → a = b)
variable (hTrans : ∀ {a b c : GTerm TSig}, le a b = true → le b c = true → le a c = true)

include hTotal hAnti hTrans in
theorem sortedInsert_comm (x y : GTerm TSig) (l : List (GTerm TSig)) :
    sortedInsert y (sortedInsert x l) = sortedInsert x (sortedInsert y l) := by
  induction l with
  | nil =>
      by_cases hxy : le x y = true
      · by_cases hyx : le y x = true
        · have : x = y := hAnti hxy hyx
          subst this; rfl
        · simp [sortedInsert_cons, hxy, hyx]
      · have hyx : le y x = true := by
          rcases hTotal x y with h | h
          · exact absurd h hxy
          · exact h
        simp [sortedInsert_cons, hxy, hyx]
  | cons c cs ih =>
      by_cases hxc : le x c = true
      · by_cases hyc : le y c = true
        · -- both go in front of `c`
          by_cases hxy : le x y = true
          · by_cases hyx : le y x = true
            · have : x = y := hAnti hxy hyx
              subst this; rfl
            · simp [sortedInsert_cons, hxc, hyc, hxy, hyx]
          · have hyx : le y x = true := by
              rcases hTotal x y with h | h
              · exact absurd h hxy
              · exact h
            simp [sortedInsert_cons, hxc, hyc, hxy, hyx]
        · -- `x` in front of `c`, `y` behind it; transitivity forces `¬ le y x`
          have hyx : le y x ≠ true := fun h => hyc (hTrans h hxc)
          simp [sortedInsert_cons, hxc, hyc, hyx]
      · by_cases hyc : le y c = true
        · -- symmetric
          have hxy : le x y ≠ true := fun h => hxc (hTrans h hyc)
          simp [sortedInsert_cons, hxc, hyc, hxy]
        · -- both behind `c`
          simp [sortedInsert_cons, hxc, hyc, ih]

end Order

end TamaleanCore.DH.Insert

/-! ## §3 The spine algebra, and `implies_eq` -/

/-!
# Group C: the spine algebra and `Good.implies_eq` for the DH exponent theory.
-/

namespace TamaleanCore.DH.Spine

open TamaleanCore TamaleanCore.DH TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-- The DH exponent-commutativity theory: `exp(exp(b,x),y) = exp(exp(b,y),x)`. -/
def dhEq (exp : TSig.FunSym) : Equations TSig :=
  [(.func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩],
    .func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨1⟩])]

/-- The normalizing constructor: build with `func`, then canonicalize the top spine. -/
def dhTop (exp : TSig.FunSym) : NormConstructor TSig :=
  fun f args => canonTop exp (.func f args)

/-- `t` is an application of the designated exponentiation symbol. -/
def IsExpApp (exp : TSig.FunSym) (t : GTerm TSig) : Prop :=
  ∃ a b, t = .func exp [a, b]

/-! ## `rebuild` -/

@[simp] theorem rebuild_nil (exp : TSig.FunSym) (base : GTerm TSig) :
    rebuild exp base [] = base := rfl

theorem rebuild_append_one (exp : TSig.FunSym) (base a : GTerm TSig)
    (l : List (GTerm TSig)) :
    rebuild exp base (l ++ [a]) = .func exp [rebuild exp base l, a] := by
  simp [rebuild, List.foldl_append]

theorem rebuild_cons (exp : TSig.FunSym) (base e : GTerm TSig) (es : List (GTerm TSig)) :
    rebuild exp base (e :: es) = rebuild exp (.func exp [base, e]) es := rfl

/-! ## `spineOf` -/

theorem spineOf_exp (exp : TSig.FunSym) (b e : GTerm TSig) :
    spineOf exp (.func exp [b, e]) = ((spineOf exp b).1, (spineOf exp b).2 ++ [e]) := by
  simp [spineOf]

@[simp] theorem spineOf_fresh (exp : TSig.FunSym) (n : Nat) :
    spineOf exp (.fresh n) = (.fresh n, []) := rfl

@[simp] theorem spineOf_const (exp : TSig.FunSym) (s : String) :
    spineOf exp (.const s) = (.const s, []) := rfl

@[simp] theorem spineOf_nil (exp : TSig.FunSym) (f : TSig.FunSym) :
    spineOf exp (.func f []) = (.func f [], []) := rfl

@[simp] theorem spineOf_one (exp : TSig.FunSym) (f : TSig.FunSym) (x : GTerm TSig) :
    spineOf exp (.func f [x]) = (.func f [x], []) := rfl

@[simp] theorem spineOf_many (exp : TSig.FunSym) (f : TSig.FunSym)
    (x y z : GTerm TSig) (rest : List (GTerm TSig)) :
    spineOf exp (.func f (x :: y :: z :: rest)) = (.func f (x :: y :: z :: rest), []) := rfl

theorem spineOf_of_not_expApp (exp : TSig.FunSym) {t : GTerm TSig}
    (h : ¬ IsExpApp exp t) : spineOf exp t = (t, []) := by
  match t with
  | .fresh n => rfl
  | .const s => rfl
  | .func f [] => rfl
  | .func f [x] => rfl
  | .func f [b, e] =>
      by_cases hf : f = exp
      · exact absurd ⟨b, e, by rw [hf]⟩ h
      · simp [spineOf, hf]
  | .func f (x :: y :: z :: rest) => rfl

theorem spineOf_fst_not_expApp (exp : TSig.FunSym) (t : GTerm TSig) :
    ¬ IsExpApp exp (spineOf exp t).1 := by
  induction t using GTerm.inductionOn with
  | fresh n => rintro ⟨a, b, h⟩; simp at h
  | const s => rintro ⟨a, b, h⟩; simp at h
  | func f args ih =>
      rcases args with _ | ⟨b0, _ | ⟨e0, _ | ⟨x, rest⟩⟩⟩
      · rintro ⟨a, b, h⟩; simp at h
      · rintro ⟨a, b, h⟩; simp at h
      · by_cases hf : f = exp
        · subst hf
          have hb := ih b0 (by simp)
          rw [spineOf_exp]
          exact hb
        · rw [spineOf, if_neg hf]
          rintro ⟨a, b, h⟩
          simp at h
          exact hf h.1
      · rintro ⟨a, b, h⟩; simp at h

theorem rebuild_spineOf (exp : TSig.FunSym) (t : GTerm TSig) :
    rebuild exp (spineOf exp t).1 (spineOf exp t).2 = t := by
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
      rcases args with _ | ⟨b0, _ | ⟨e0, _ | ⟨x, rest⟩⟩⟩
      · rfl
      · rfl
      · by_cases hf : f = exp
        · subst hf
          rw [spineOf_exp, rebuild_append_one, ih b0 (by simp)]
        · rw [spineOf, if_neg hf]
          rfl
      · rfl

private theorem spineOf_rebuild_aux (exp : TSig.FunSym) {base : GTerm TSig}
    (h : ¬ IsExpApp exp base) :
    ∀ (r : List (GTerm TSig)), spineOf exp (rebuild exp base r.reverse) = (base, r.reverse) := by
  intro r
  induction r with
  | nil => simpa using spineOf_of_not_expApp exp h
  | cons a rs ih =>
      rw [List.reverse_cons, rebuild_append_one, spineOf_exp, ih]

theorem spineOf_rebuild (exp : TSig.FunSym) {base : GTerm TSig}
    (h : ¬ IsExpApp exp base) (l : List (GTerm TSig)) :
    spineOf exp (rebuild exp base l) = (base, l) := by
  have := spineOf_rebuild_aux exp h l.reverse
  rwa [List.reverse_reverse] at this

/-! ## Equational consequences -/

theorem eq_rebuild_congr (exp : TSig.FunSym) {s t : GTerm TSig} :
    ∀ (l : List (GTerm TSig)), EquationalEq (dhEq exp) s t →
      EquationalEq (dhEq exp) (rebuild exp s l) (rebuild exp t l) := by
  intro l
  induction l generalizing s t with
  | nil => intro h; exact h
  | cons e es ih =>
      intro h
      rw [rebuild_cons, rebuild_cons]
      exact ih (.congr (.cons h (.cons (.refl e) .nil)))

theorem eq_swap_last (exp : TSig.FunSym) (base a b : GTerm TSig) :
    EquationalEq (dhEq exp) (.func exp [.func exp [base, a], b])
      (.func exp [.func exp [base, b], a]) := by
  have hmem :
      ((GTermPattern.func exp
          [.func exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩] : GTermPattern TSig),
       (GTermPattern.func exp
          [.func exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨1⟩] : GTermPattern TSig))
        ∈ dhEq exp := by
    simp [dhEq]
  have h := EquationalEq.equation hmem
    (fun id => if id.val = 0 then base else if id.val = 1 then a else b)
  simpa using h

theorem eq_rebuild_move_last (exp : TSig.FunSym) (a : GTerm TSig) :
    ∀ (l : List (GTerm TSig)) (base : GTerm TSig),
      EquationalEq (dhEq exp) (rebuild exp base (l ++ [a])) (rebuild exp base (a :: l)) := by
  intro l
  induction l with
  | nil => intro base; exact .refl _
  | cons e es ih =>
      intro base
      have h1 : EquationalEq (dhEq exp)
          (rebuild exp base ((e :: es) ++ [a]))
          (rebuild exp (.func exp [base, e]) (a :: es)) := by
        rw [List.cons_append, rebuild_cons]
        exact ih _
      have h2 : EquationalEq (dhEq exp)
          (rebuild exp (.func exp [base, e]) (a :: es))
          (rebuild exp base (a :: e :: es)) := by
        rw [rebuild_cons, rebuild_cons, rebuild_cons]
        exact eq_rebuild_congr exp es (eq_swap_last exp base e a)
      exact .trans h1 h2

theorem eq_rebuild_sortedInsert (exp : TSig.FunSym) (a : GTerm TSig) :
    ∀ (l : List (GTerm TSig)) (base : GTerm TSig),
      EquationalEq (dhEq exp) (rebuild exp base (l ++ [a]))
        (rebuild exp base (sortedInsert a l)) := by
  intro l
  induction l with
  | nil => intro base; exact .refl _
  | cons y ys ih =>
      intro base
      by_cases hle : le a y
      · rw [sortedInsert, if_pos hle]
        exact eq_rebuild_move_last exp a (y :: ys) base
      · rw [sortedInsert, if_neg hle, List.cons_append, rebuild_cons, rebuild_cons]
        exact ih _

/-! ## The payoff -/

theorem canonTop_exp (exp : TSig.FunSym) (nb ne : GTerm TSig) :
    canonTop exp (.func exp [nb, ne])
      = rebuild exp (spineOf exp nb).1 (sortedInsert ne (spineOf exp nb).2) := by
  simp [canonTop]

theorem dhTop_implies_eq (exp : TSig.FunSym) (f : TSig.FunSym) (args : List (GTerm TSig)) :
    EquationalEq (dhEq exp) (.func f args) (dhTop exp f args) := by
  show EquationalEq (dhEq exp) (.func f args) (canonTop exp (.func f args))
  rcases args with _ | ⟨nb, _ | ⟨ne, _ | ⟨x, rest⟩⟩⟩
  · exact .refl _
  · exact .refl _
  · by_cases hf : f = exp
    · rw [hf, canonTop_exp]
      have hb : rebuild exp (spineOf exp nb).1 (spineOf exp nb).2 = nb :=
        rebuild_spineOf exp nb
      have hstep : (GTerm.func exp [nb, ne] : GTerm TSig)
          = rebuild exp (spineOf exp nb).1 ((spineOf exp nb).2 ++ [ne]) := by
        rw [rebuild_append_one, hb]
      rw [hstep]
      exact eq_rebuild_sortedInsert exp ne (spineOf exp nb).2 (spineOf exp nb).1
    · rw [canonTop, if_neg hf]
      exact .refl _
  · exact .refl _

end TamaleanCore.DH.Spine

/-! ## §4 Fixed points, and `normalizes` -/

/-!
# Group D: `dhNorm` is `norm dhTop`, and normal forms are fixed points

Two results:

* `dhNorm_eq_norm` — the existing `dhNorm` *is* `norm (dhTop exp)`, so the specification
  in `NormalizationSpec.lean` really talks about the implemented normalizer;
* `dhTop_normalizes` — the `Good.normalizes` field: `dhTop exp` applied to already
  normalized arguments returns a fixed point of `norm (dhTop exp)`.

The order facts about `DH.le` (totality, transitivity, antisymmetry) are taken as
explicit hypotheses; they are proved elsewhere.
-/

namespace TamaleanCore.DH.Fix

open TamaleanCore TamaleanCore.DH TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-- The DH exponent-commutativity theory `exp(exp(b,x),y) = exp(exp(b,y),x)`. -/
def dhEq {TSig : GTermSignature} (exp : TSig.FunSym) : Equations TSig :=
  [(.func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩],
    .func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨1⟩])]

/-- The normalizing constructor for `dhEq`: `canonTop` on the rebuilt application. -/
def dhTop {TSig : GTermSignature} (exp : TSig.FunSym) : NormConstructor TSig :=
  fun f args => canonTop exp (.func f args)

/-- `t` is a two-argument application of `exp` — exactly the shape `spineOf` and
`canonTop` look through. -/
def IsExpApp (exp : TSig.FunSym) (t : GTerm TSig) : Prop := ∃ b e, t = .func exp [b, e]

/-! ## 1. `dhNorm` is `norm (dhTop exp)` -/

lemma dhNormList_eq (exp : TSig.FunSym) (ts : List (GTerm TSig)) :
    dhNormList exp ts = ts.map (dhNorm exp) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [dhNormList, ih]

/-- **The bridge**: the implemented `dhNorm` is the specification's `norm` for the
normalizing constructor `dhTop`. -/
theorem dhNorm_eq_norm (exp : TSig.FunSym) (t : GTerm TSig) :
    dhNorm exp t = norm (dhTop exp) t := by
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
      show canonTop exp (.func f (dhNormList exp args)) = dhTop exp f (normList (dhTop exp) args)
      simp only [dhTop, normList_eq, dhNormList_eq]
      exact congrArg (canonTop exp) (congrArg (GTerm.func f) (List.map_congr_left ih))

/-! ## 2. Plumbing: `spineOf`, `rebuild`, `canonTop` -/

lemma spineOf_exp (exp : TSig.FunSym) (b e : GTerm TSig) :
    spineOf exp (.func exp [b, e]) = ((spineOf exp b).1, (spineOf exp b).2 ++ [e]) := by
  simp [spineOf]

lemma spineOf_ne (exp f : TSig.FunSym) (hf : f ≠ exp) (b e : GTerm TSig) :
    spineOf exp (.func f [b, e]) = (.func f [b, e], []) := by
  simp [spineOf, hf]

lemma spineOf_len (exp f : TSig.FunSym) (args : List (GTerm TSig)) (h : args.length ≠ 2) :
    spineOf exp (.func f args) = (.func f args, []) := by
  match args with
  | [] => rfl
  | [a] => rfl
  | [a, b] => simp at h
  | a :: b :: c :: rest => rfl

lemma canonTop_exp (exp : TSig.FunSym) (nb ne : GTerm TSig) :
    canonTop exp (.func exp [nb, ne])
      = rebuild exp (spineOf exp nb).1 (sortedInsert ne (spineOf exp nb).2) := by
  simp [canonTop]

lemma canonTop_ne (exp f : TSig.FunSym) (hf : f ≠ exp) (nb ne : GTerm TSig) :
    canonTop exp (.func f [nb, ne]) = .func f [nb, ne] := by
  simp [canonTop, hf]

lemma canonTop_len (exp f : TSig.FunSym) (args : List (GTerm TSig)) (h : args.length ≠ 2) :
    canonTop exp (.func f args) = .func f args := by
  match args with
  | [] => rfl
  | [a] => rfl
  | [a, b] => simp at h
  | a :: b :: c :: rest => rfl

lemma rebuild_nil (exp : TSig.FunSym) (base : GTerm TSig) : rebuild exp base [] = base := rfl

lemma rebuild_append_one (exp : TSig.FunSym) (base a : GTerm TSig) (l : List (GTerm TSig)) :
    rebuild exp base (l ++ [a]) = .func exp [rebuild exp base l, a] := by
  simp [rebuild]

lemma not_expApp_of_len {exp f : TSig.FunSym} {args : List (GTerm TSig)} (h : args.length ≠ 2) :
    ¬ IsExpApp exp (.func f args) := by
  rintro ⟨b, e, hb⟩
  injection hb with h1 h2
  exact h (by rw [h2]; rfl)

lemma not_expApp_of_ne {exp f : TSig.FunSym} (hf : f ≠ exp) {args : List (GTerm TSig)} :
    ¬ IsExpApp exp (.func f args) := by
  rintro ⟨b, e, hb⟩
  injection hb with h1 h2
  exact hf h1

lemma not_expApp_fresh {exp : TSig.FunSym} (n : Nat) :
    ¬ IsExpApp exp (.fresh (TSig := TSig) n) := by
  rintro ⟨b, e, hb⟩; exact GTerm.noConfusion hb

lemma not_expApp_const {exp : TSig.FunSym} (s : String) :
    ¬ IsExpApp exp (.const (TSig := TSig) s) := by
  rintro ⟨b, e, hb⟩; exact GTerm.noConfusion hb

lemma spineOf_of_not_expApp (exp : TSig.FunSym) {t : GTerm TSig} (h : ¬ IsExpApp exp t) :
    spineOf exp t = (t, []) := by
  match t with
  | .fresh n => rfl
  | .const s => rfl
  | .func f args =>
      by_cases hl : args.length = 2
      · match args, hl with
        | [a, b], _ =>
            have hf : f ≠ exp := by rintro rfl; exact h ⟨a, b, rfl⟩
            exact spineOf_ne exp f hf a b
      · exact spineOf_len exp f args hl

/-- The base of a spine is never itself an `exp` application. -/
lemma spineOf_fst_not_expApp (exp : TSig.FunSym) (t : GTerm TSig) :
    ¬ IsExpApp exp (spineOf exp t).1 := by
  induction t using GTerm.inductionOn with
  | fresh n => exact not_expApp_fresh n
  | const s => exact not_expApp_const s
  | func f args ih =>
      by_cases hl : args.length = 2
      · match args, hl, ih with
        | [a, b], _, ih =>
            by_cases hf : f = exp
            · subst hf
              rw [spineOf_exp]
              exact ih a (by simp)
            · rw [spineOf_ne exp f hf]
              exact not_expApp_of_ne hf
      · rw [spineOf_len exp f args hl]
        exact not_expApp_of_len hl

/-- `spineOf` loses nothing: rebuilding from the spine gives the term back. -/
lemma rebuild_spineOf (exp : TSig.FunSym) (t : GTerm TSig) :
    rebuild exp (spineOf exp t).1 (spineOf exp t).2 = t := by
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
      by_cases hl : args.length = 2
      · match args, hl, ih with
        | [a, b], _, ih =>
            by_cases hf : f = exp
            · subst hf
              rw [spineOf_exp]
              simp only [rebuild, List.foldl_append, List.foldl_cons, List.foldl_nil]
              rw [show (List.foldl (fun acc e => GTerm.func f [acc, e])
                          (spineOf f a).1 (spineOf f a).2)
                      = rebuild f (spineOf f a).1 (spineOf f a).2 from rfl, ih a (by simp)]
            · rw [spineOf_ne exp f hf]; rfl
      · rw [spineOf_len exp f args hl]; rfl

/-- Right-to-left list recursor (`List.reverseRecOn` is not available at these imports). -/
theorem snocRec {α : Type _} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ (l : List α) (a : α), motive l → motive (l ++ [a])) : ∀ l, motive l := by
  intro l
  have key : ∀ r : List α, motive r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons a r ih => simpa [List.reverse_cons] using snoc r.reverse a ih
  simpa using key l.reverse

/-- Reading a rebuilt tower back off: the spine of `rebuild exp base l` is `(base, l)`,
provided `base` is not itself an `exp` application. -/
lemma spineOf_rebuild (exp : TSig.FunSym) {base : GTerm TSig} (h : ¬ IsExpApp exp base)
    (l : List (GTerm TSig)) : spineOf exp (rebuild exp base l) = (base, l) := by
  induction l using snocRec with
  | nil => exact spineOf_of_not_expApp exp h
  | snoc l a ih => rw [rebuild_append_one, spineOf_exp, ih]

/-- Consequently `rebuild` is injective in its exponent list. -/
lemma rebuild_inj (exp : TSig.FunSym) {base : GTerm TSig} (h : ¬ IsExpApp exp base)
    {l m : List (GTerm TSig)} (heq : rebuild exp base l = rebuild exp base m) : l = m := by
  have h1 := congrArg (fun p => Prod.snd p) (heq ▸ (spineOf_rebuild exp h l))
  exact (by simpa [spineOf_rebuild exp h m] using h1 : m = l).symm

/-! ## 3. Sorted exponent lists -/

/-- `l` is sorted for the structural order `DH.le`. -/
def Sorted (l : List (GTerm TSig)) : Prop := l.Pairwise (fun a b => le a b = true)

lemma sorted_nil : Sorted ([] : List (GTerm TSig)) := List.Pairwise.nil

lemma sorted_cons {y : GTerm TSig} {ys : List (GTerm TSig)} :
    Sorted (y :: ys) ↔ ((∀ z ∈ ys, le y z = true) ∧ Sorted ys) := by
  simp [Sorted, List.pairwise_cons]

lemma sorted_append_one {l : List (GTerm TSig)} {a : GTerm TSig} :
    Sorted (l ++ [a]) ↔ (Sorted l ∧ ∀ y ∈ l, le y a = true) := by
  simp [Sorted, List.pairwise_append]

lemma sortedInsert_mem {x : GTerm TSig} {l : List (GTerm TSig)} {z : GTerm TSig}
    (hz : z ∈ sortedInsert x l) : z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [sortedInsert] at hz; exact Or.inl hz
  | cons y ys ih =>
      rw [sortedInsert] at hz
      split at hz
      · rcases List.mem_cons.mp hz with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rcases List.mem_cons.mp hz with h | h
        · exact Or.inr (by simp [h])
        · rcases ih h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (by simp [h'])

/-- Insertion keeps a sorted list sorted.  Uses totality and transitivity of `le`. -/
lemma sortedInsert_sorted
    (htot : ∀ a b : GTerm TSig, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : GTerm TSig, le a b = true → le b c = true → le a c = true)
    (x : GTerm TSig) : ∀ {l : List (GTerm TSig)}, Sorted l → Sorted (sortedInsert x l)
  | [], _ => by simp [sortedInsert, Sorted]
  | y :: ys, hs => by
      rw [sorted_cons] at hs
      rw [sortedInsert]
      split
      · rename_i hxy
        rw [sorted_cons]
        refine ⟨?_, by rw [sorted_cons]; exact hs⟩
        intro z hz
        rcases List.mem_cons.mp hz with h | h
        · exact h ▸ hxy
        · exact htrans _ _ _ hxy (hs.1 z h)
      · rename_i hxy
        have hyx : le y x = true := by
          rcases htot x y with h | h
          · exact absurd h hxy
          · exact h
        rw [sorted_cons]
        refine ⟨?_, sortedInsert_sorted htot htrans x hs.2⟩
        intro z hz
        rcases sortedInsert_mem hz with h | h
        · exact h ▸ hyx
        · exact hs.1 z h

private lemma cons_eq_append_of_all_eq {y : GTerm TSig} :
    ∀ {ys : List (GTerm TSig)}, (∀ z ∈ ys, z = y) → y :: ys = ys ++ [y]
  | [], _ => rfl
  | z :: zs, h => by
      have hz : z = y := h z (by simp)
      subst hz
      have ih := cons_eq_append_of_all_eq (ys := zs) (fun w hw => h w (by simp [hw]))
      simpa using congrArg (List.cons z) ih

/-- Inserting an element that is at least everything in a sorted list appends it.
Uses antisymmetry of `le` (for the ties). -/
lemma sortedInsert_eq_append
    (hanti : ∀ a b : GTerm TSig, le a b = true → le b a = true → a = b)
    {a : GTerm TSig} : ∀ {l : List (GTerm TSig)}, Sorted l → (∀ y ∈ l, le y a = true) →
      sortedInsert a l = l ++ [a]
  | [], _, _ => rfl
  | y :: ys, hs, hle => by
      rw [sorted_cons] at hs
      rw [sortedInsert]
      split
      · rename_i hay
        have hya : le y a = true := hle y (by simp)
        have hEq : a = y := hanti _ _ hay hya
        subst hEq
        have hall : ∀ z ∈ ys, z = a := fun z hz => hanti _ _ (hle z (by simp [hz])) (hs.1 z hz)
        simpa using congrArg (List.cons a) (cons_eq_append_of_all_eq hall)
      · have ih := sortedInsert_eq_append hanti hs.2 (fun z hz => hle z (by simp [hz]))
        simpa using congrArg (List.cons y) ih

/-! ## 4. Canonical terms

Rather than characterizing arbitrary fixed points of `norm (dhTop exp)` directly, we
introduce the structural predicate `Canon` and prove

* `canon_norm`   — `norm (dhTop exp) t` is always `Canon`, hence so is every fixed point;
* `canon_norm_eq`— every `Canon` term is a fixed point.

`Canon` is the workable invariant: it is preserved by the constructions `canonTop`
performs, and it hands back the spine facts (`canon_spine`) the tower criterion needs. -/

mutual

/-- `t` is built entirely out of `canonTop`-fixed applications. -/
def Canon (exp : TSig.FunSym) : GTerm TSig → Prop
  | .fresh _ => True
  | .const _ => True
  | .func f args => CanonList exp args ∧ canonTop exp (.func f args) = .func f args

def CanonList (exp : TSig.FunSym) : List (GTerm TSig) → Prop
  | [] => True
  | t :: ts => Canon exp t ∧ CanonList exp ts

end

lemma canonList_iff (exp : TSig.FunSym) (l : List (GTerm TSig)) :
    CanonList exp l ↔ ∀ a ∈ l, Canon exp a := by
  induction l with
  | nil => simp [CanonList]
  | cons t ts ih => simp [CanonList, ih]

lemma canon_func (exp f : TSig.FunSym) (args : List (GTerm TSig)) :
    Canon exp (.func f args) ↔
      ((∀ a ∈ args, Canon exp a) ∧ canonTop exp (.func f args) = .func f args) := by
  show (CanonList exp args ∧ _) ↔ _
  rw [canonList_iff]

/-- Canonical terms are fixed points of `norm (dhTop exp)`. -/
theorem canon_norm_eq (exp : TSig.FunSym) :
    ∀ t : GTerm TSig, Canon exp t → norm (dhTop exp) t = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; rfl
  | const s => intro _; rfl
  | func f args ih =>
      intro h
      rw [canon_func] at h
      show dhTop exp f (normList (dhTop exp) args) = _
      simp only [dhTop, normList_eq]
      have hmap : args.map (norm (dhTop exp)) = args := by
        have hc := List.map_congr_left (l := args) (f := norm (dhTop exp)) (g := id)
          (fun a ha => ih a ha (h.1 a ha))
        simpa using hc
      rw [hmap]
      exact h.2

/-- The spine of a canonical term: canonical base, canonical and sorted exponents. -/
theorem canon_spine
    (htot : ∀ a b : GTerm TSig, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : GTerm TSig, le a b = true → le b c = true → le a c = true)
    (exp : TSig.FunSym) :
    ∀ t : GTerm TSig, Canon exp t →
      Canon exp (spineOf exp t).1 ∧ (∀ e ∈ (spineOf exp t).2, Canon exp e)
        ∧ Sorted (spineOf exp t).2 := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro h
      rw [spineOf_of_not_expApp exp (not_expApp_fresh n)]
      exact ⟨h, by simp, sorted_nil⟩
  | const s =>
      intro h
      rw [spineOf_of_not_expApp exp (not_expApp_const s)]
      exact ⟨h, by simp, sorted_nil⟩
  | func f args ih =>
      by_cases hl : args.length = 2
      · match args, hl, ih with
        | [a, b], _, ih =>
            by_cases hf : f = exp
            · subst hf
              intro h
              rw [canon_func] at h
              have hca : Canon f a := h.1 a (by simp)
              have hcb : Canon f b := h.1 b (by simp)
              obtain ⟨hbase, hes, hsorted⟩ := ih a (by simp) hca
              -- the top application being `canonTop`-fixed forces the appended spine sorted
              have hins : sortedInsert b (spineOf f a).2 = (spineOf f a).2 ++ [b] := by
                refine rebuild_inj f (spineOf_fst_not_expApp f a) ?_
                rw [← canonTop_exp, h.2, rebuild_append_one, rebuild_spineOf]
              rw [spineOf_exp]
              refine ⟨hbase, ?_, ?_⟩
              · intro e he
                rcases List.mem_append.mp he with h' | h'
                · exact hes e h'
                · rw [List.mem_singleton.mp h']; exact hcb
              · rw [← hins]
                exact sortedInsert_sorted htot htrans b hsorted
            · intro h
              rw [spineOf_ne exp f hf]
              exact ⟨h, by simp, sorted_nil⟩
      · intro h
        rw [spineOf_len exp f args hl]
        exact ⟨h, by simp, sorted_nil⟩

/-- **The fixed-point criterion for towers**, in `Canon` form: a sorted tower over a
canonical, non-`exp` base is canonical. -/
theorem canon_rebuild
    (hanti : ∀ a b : GTerm TSig, le a b = true → le b a = true → a = b)
    (exp : TSig.FunSym) {base : GTerm TSig} (hb : Canon exp base) (hnb : ¬ IsExpApp exp base) :
    ∀ l : List (GTerm TSig), (∀ e ∈ l, Canon exp e) → Sorted l →
      Canon exp (rebuild exp base l) := by
  intro l
  induction l using snocRec with
  | nil => intro _ _; exact hb
  | snoc l a ih =>
      intro hce hs
      have hs' := sorted_append_one.mp hs
      have hcl : ∀ e ∈ l, Canon exp e := fun e he => hce e (by simp [he])
      have hca : Canon exp a := hce a (by simp)
      have hR : Canon exp (rebuild exp base l) := ih hcl hs'.1
      rw [rebuild_append_one, canon_func]
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with h | h
        · exact h ▸ hR
        · rw [List.mem_singleton.mp h]; exact hca
      · rw [canonTop_exp, spineOf_rebuild exp hnb,
          sortedInsert_eq_append hanti hs'.1 hs'.2, rebuild_append_one]

/-- `canonTop` on canonical arguments produces a canonical term. -/
theorem canon_canonTop
    (hanti : ∀ a b : GTerm TSig, le a b = true → le b a = true → a = b)
    (htot : ∀ a b : GTerm TSig, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : GTerm TSig, le a b = true → le b c = true → le a c = true)
    (exp f : TSig.FunSym) (args : List (GTerm TSig)) (h : ∀ a ∈ args, Canon exp a) :
    Canon exp (canonTop exp (.func f args)) := by
  by_cases hl : args.length = 2
  · match args, hl, h with
    | [a, b], _, h =>
        by_cases hf : f = exp
        · subst hf
          rw [canonTop_exp]
          obtain ⟨hbase, hes, hsorted⟩ := canon_spine htot htrans f a (h a (by simp))
          refine canon_rebuild hanti f hbase (spineOf_fst_not_expApp f a) _ ?_ ?_
          · intro e he
            rcases sortedInsert_mem he with h' | h'
            · rw [h']; exact h b (by simp)
            · exact hes e h'
          · exact sortedInsert_sorted htot htrans b hsorted
        · rw [canonTop_ne exp f hf, canon_func]
          exact ⟨h, canonTop_ne exp f hf a b⟩
  · rw [canonTop_len exp f args hl, canon_func]
    exact ⟨h, canonTop_len exp f args hl⟩

/-- Every normal form is canonical. -/
theorem canon_norm
    (hanti : ∀ a b : GTerm TSig, le a b = true → le b a = true → a = b)
    (htot : ∀ a b : GTerm TSig, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : GTerm TSig, le a b = true → le b c = true → le a c = true)
    (exp : TSig.FunSym) (t : GTerm TSig) : Canon exp (norm (dhTop exp) t) := by
  induction t using GTerm.inductionOn with
  | fresh n => exact trivial
  | const s => exact trivial
  | func f args ih =>
      show Canon exp (dhTop exp f (normList (dhTop exp) args))
      simp only [dhTop, normList_eq]
      refine canon_canonTop hanti htot htrans exp f _ ?_
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact ih q hq

/-- A fixed point of `norm (dhTop exp)` is canonical. -/
theorem canon_of_isNormalized
    (hanti : ∀ a b : GTerm TSig, le a b = true → le b a = true → a = b)
    (htot : ∀ a b : GTerm TSig, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : GTerm TSig, le a b = true → le b c = true → le a c = true)
    (exp : TSig.FunSym) {t : GTerm TSig} (h : IsNormalized (dhTop exp) t) : Canon exp t :=
  h ▸ canon_norm hanti htot htrans exp t

/-! ## 5. The `Good.normalizes` field -/

/-- **The fixed-point criterion for towers**, as asked for: a sorted tower of normalized
exponents over a normalized, non-`exp` base is a fixed point of `norm (dhTop exp)`. -/
theorem norm_rebuild_of_sorted
    (hanti : ∀ a b : GTerm TSig, le a b = true → le b a = true → a = b)
    (htot : ∀ a b : GTerm TSig, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : GTerm TSig, le a b = true → le b c = true → le a c = true)
    (exp : TSig.FunSym) {base : GTerm TSig} {l : List (GTerm TSig)}
    (hbase : norm (dhTop exp) base = base) (hnb : ¬ IsExpApp exp base)
    (hl : ∀ e ∈ l, norm (dhTop exp) e = e) (hs : Sorted l) :
    norm (dhTop exp) (rebuild exp base l) = rebuild exp base l :=
  canon_norm_eq exp _
    (canon_rebuild hanti exp (canon_of_isNormalized hanti htot htrans exp hbase) hnb l
      (fun e he => canon_of_isNormalized hanti htot htrans exp (hl e he)) hs)

/-- **`Good.normalizes` for `dhTop`**: applied to normalized arguments, `dhTop exp`
returns a term already in normal form. -/
theorem dhTop_normalizes
    (hanti : ∀ a b : GTerm TSig, le a b = true → le b a = true → a = b)
    (htot : ∀ a b : GTerm TSig, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : GTerm TSig, le a b = true → le b c = true → le a c = true)
    (exp f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ∀ a ∈ args, IsNormalized (dhTop exp) a) :
    IsNormalized (dhTop exp) (dhTop exp f args) :=
  canon_norm_eq exp _
    (canon_canonTop hanti htot htrans exp f args
      (fun a ha => canon_of_isNormalized hanti htot htrans exp (h a ha)))

end TamaleanCore.DH.Fix

/-! ## §5 The obligation, discharged -/

namespace TamaleanCore.DH

open TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-- The DH equational theory: one equation, exponent commutativity. -/
abbrev dhEq (exp : TSig.FunSym) : Equations TSig := Spine.dhEq exp

/-- The DH normalizing constructor: `GTerm.func` followed by `canonTop`. -/
abbrev dhTop (exp : TSig.FunSym) : NormConstructor TSig := Spine.dhTop exp

/-- `sortedInsert` commutes — §2 with §1's order facts supplied. -/
theorem sortedInsert_comm (x y : GTerm TSig) (l : List (GTerm TSig)) :
    sortedInsert y (sortedInsert x l) = sortedInsert x (sortedInsert y l) :=
  Insert.sortedInsert_comm le_total le_antisymm le_trans x y l

/-- `Good.eq_implies`: both sides of the equation normalize to the same tower.

`spineOf` undoes `rebuild` (§3), so each side is the common base with the two exponents
inserted in the opposite order — and the insertions commute (§2).  This is the
condition the ordering fix was for: with a non-antisymmetric order the two insertion
orders give different lists, and the two sides get different normal forms. -/
theorem dhTop_eq_implies (exp : TSig.FunSym) :
    ∀ lhs rhs, (lhs, rhs) ∈ dhEq exp →
      ∀ tv, norm (dhTop exp) (lhs.eval tv) = norm (dhTop exp) (rhs.eval tv) := by
  intro lhs rhs hmem tv
  simp only [dhEq, Spine.dhEq, List.mem_singleton, Prod.mk.injEq] at hmem
  obtain ⟨rfl, rfl⟩ := hmem
  have hstep : ∀ P Q : GTerm TSig,
      norm (dhTop exp) (GTerm.func exp [GTerm.func exp [tv ⟨0⟩, P], Q])
        = rebuild exp (spineOf exp (norm (dhTop exp) (tv ⟨0⟩))).1
            (sortedInsert (norm (dhTop exp) Q)
              (sortedInsert (norm (dhTop exp) P)
                (spineOf exp (norm (dhTop exp) (tv ⟨0⟩))).2)) := by
    intro P Q
    simp only [norm, normList, dhTop, Spine.dhTop, Spine.canonTop_exp]
    rw [Spine.spineOf_rebuild exp (Spine.spineOf_fst_not_expApp exp _)]
  simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
  rw [hstep (tv ⟨1⟩) (tv ⟨2⟩), hstep (tv ⟨2⟩) (tv ⟨1⟩), sortedInsert_comm]

/-- **`canonTop` is a good normalizing constructor for the DH theory.**  All three
conditions of `Normalization.Good`, none of them assumed. -/
theorem dhTop_good (exp : TSig.FunSym) : Good (dhEq exp) (dhTop exp) where
  eq_implies := dhTop_eq_implies exp
  implies_eq := Spine.dhTop_implies_eq exp
  normalizes := Fix.dhTop_normalizes (fun _ _ h₁ h₂ => le_antisymm h₁ h₂) le_total
    (fun _ _ _ h₁ h₂ => le_trans h₁ h₂) exp

/-- **The payoff.**  `dhNorm` decides equality modulo exponent commutativity:
`dhNorm exp s = dhNorm exp t` *is* `s ≈ t` modulo `exp(exp(b,x),y) = exp(exp(b,y),x)`. -/
theorem dhNorm_isNormalizingFor (exp : TSig.FunSym) :
    IsNormalizingFor (dhEq exp) (dhNorm exp) := by
  intro s t
  rw [Fix.dhNorm_eq_norm, Fix.dhNorm_eq_norm]
  exact isNormalizingFor (dhTop_good exp) s t

/-- …so the theory is decidable: normalize and compare. -/
def decDhEq (exp : TSig.FunSym) (s t : GTerm TSig) :
    Decidable (EquationalEq (dhEq exp) s t) :=
  decEquationalEq (dhNorm_isNormalizingFor exp) s t

/-- …and `dhNorm` really does produce normal forms. -/
theorem dhNorm_idempotent (exp : TSig.FunSym) (t : GTerm TSig) :
    dhNorm exp (dhNorm exp t) = dhNorm exp t := by
  rw [Fix.dhNorm_eq_norm, Fix.dhNorm_eq_norm]
  exact norm_idempotent (dhTop_good exp) t

end TamaleanCore.DH

/-! ## §6 The payoff, concretely

A two-symbol signature, and the DH identity decided by `decide` in the kernel.  The
`↔` is doing real work in both directions: it proves the identities *and* refutes a
non-identity, which a one-directional "normalizing is sound" lemma could not. -/

namespace TamaleanCore.DH.Demo

open TamaleanCore TamaleanCore.DH TamaleanCore.Normalization

inductive F | e
  deriving DecidableEq

/-- One binary symbol, `exp`. -/
def sig : GTermSignature where
  FunSym := F
  funArity | .e => 2
  funName | .e => "exp"
  funSymbols := [.e]

private abbrev T := GTerm sig
private def g : T := .const "g"
private def a : T := .fresh 0
private def b : T := .fresh 1
private def c : T := .fresh 2
private def ex (s t : T) : T := .func .e [s, t]

-- `(g^a)^b` and `(g^b)^a` share a normal form …
example : dhNorm F.e (ex (ex g a) b) = dhNorm F.e (ex (ex g b) a) := by decide

-- … and are therefore equal modulo the theory.
example : EquationalEq (dhEq F.e) (ex (ex g a) b) (ex (ex g b) a) :=
  (dhNorm_isNormalizingFor F.e (ex (ex g a) b) (ex (ex g b) a)).mpr (by decide)

/-- Iterated towers too — any permutation of the exponents.  This is the case a
single commutativity rewrite does not reach, and where flatten-and-sort earns its
keep. -/
example : EquationalEq (dhEq F.e) (ex (ex (ex g a) b) c) (ex (ex (ex g c) a) b) :=
  (dhNorm_isNormalizingFor F.e (ex (ex (ex g a) b) c) (ex (ex (ex g c) a) b)).mpr (by decide)

/-- And the other direction: distinct exponents are *not* identified.  This is what
makes the theory a theory rather than a collapse — it needs the `←` of the
biconditional, which is exactly what `Good` buys and a soundness-only lemma does not. -/
example : ¬ EquationalEq (dhEq F.e) (ex g a) (ex g b) := by
  intro h
  have h' := (dhNorm_isNormalizingFor F.e (ex g a) (ex g b)).mp h
  revert h'
  decide

end TamaleanCore.DH.Demo
