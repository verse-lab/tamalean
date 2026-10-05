import TamaleanCore.Theory.Spine
import TamaleanCore.Theory.NormalizationSpec

/-!
# The spine algebra, and what `canonTop` normalizes

Everything one binary symbol's spine theory needs, generic in the symbol:

* `towerEq f` — the one equation `f(f(b,x),y) = f(f(b,y),x)` (reorder the list), and
  `towerTop f` — the normalizing constructor `canonTop f` on the rebuilt application;
* the `spineOf`/`rebuild` algebra (`rebuild_spineOf`, `spineOf_rebuild`, `rebuild_inj`,
  the `not_expApp_*` shape facts) and `NormalizerCert.stays_equal` for `towerEq`
  (`towerTop_stays_equal`): reordering a spine's list is a chain of instances of the one
  equation — no order facts needed;
* `Canon`, the structural invariant every output of `norm (towerTop f)` satisfies
  (`canon_norm`) and every `Canon` term is a fixed point (`canon_norm_eq`); from it,
  `NormalizerCert.output_normal` (`towerTop_output_normal`) — "a normalized base has a sorted spine" is
  *proved* through `canon_spine`, never assumed.  The order facts about `le` are taken as
  explicit hypotheses here (`hanti`, `htot`, `htrans`), exactly as the DH development
  did; `TermOrder` discharges them.

This was the DH normalizer's spec §3 (`DH.Spine`) and §4 (`DH.Fix`), plus two shape lemmas
from DH's determinate matching, verbatim: the development never used anything about DH
beyond the name of its symbol, which keeps its historical binder name `exp` here.
`DH.Spine` and `DH.Fix` re-export every name (and alias `dhEq`/`dhTop`/`IsExpApp` to
`towerEq`/`towerTop`/`IsApp`), so the DH proofs are unchanged clients.  What is *not*
here is anything mentioning `dhNorm` by name (`Fix.dhNorm_eq_norm`) and the DH
`equations_agree`/`NormalizerCert` instance itself — those live in the separate DH
theory library, which core never imports.
-/

namespace TamaleanCore.Spine

open TamaleanCore TamaleanCore.TermOrder TamaleanCore.Sorted TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-! ## The equation set and the normalizing constructor -/

/-- The spine-reordering theory of `exp`: `exp(exp(b,x),y) = exp(exp(b,y),x)`.  For
DH this is exponent commutativity; it is the equation every spine symbol satisfies. -/
def towerEq (exp : TSig.FunSym) : Equations TSig :=
  [(.func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩],
    .func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨1⟩])]

/-- The normalizing constructor: build with `func`, then canonicalize the top spine. -/
def towerTop (exp : TSig.FunSym) : NormConstructor TSig :=
  fun f args => canonTop exp (.func f args)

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
    (h : ¬ IsApp exp t) : spineOf exp t = (t, []) := by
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
    ¬ IsApp exp (spineOf exp t).1 := by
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
        · rw [spineOf, ite_eq_right hf]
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
        · rw [spineOf, ite_eq_right hf]
          rfl
      · rfl

private theorem spineOf_rebuild_aux (exp : TSig.FunSym) {base : GTerm TSig}
    (h : ¬ IsApp exp base) :
    ∀ (r : List (GTerm TSig)), spineOf exp (rebuild exp base r.reverse) = (base, r.reverse) := by
  intro r
  induction r with
  | nil => simpa using spineOf_of_not_expApp exp h
  | cons a rs ih =>
      rw [List.reverse_cons, rebuild_append_one, spineOf_exp, ih]

theorem spineOf_rebuild (exp : TSig.FunSym) {base : GTerm TSig}
    (h : ¬ IsApp exp base) (l : List (GTerm TSig)) :
    spineOf exp (rebuild exp base l) = (base, l) := by
  have := spineOf_rebuild_aux exp h l.reverse
  rwa [List.reverse_reverse] at this

/-! ## Equational consequences -/

theorem eq_rebuild_congr (exp : TSig.FunSym) {s t : GTerm TSig} :
    ∀ (l : List (GTerm TSig)), EquationalEq (towerEq exp) s t →
      EquationalEq (towerEq exp) (rebuild exp s l) (rebuild exp t l) := by
  intro l
  induction l generalizing s t with
  | nil => intro h; exact h
  | cons e es ih =>
      intro h
      rw [rebuild_cons, rebuild_cons]
      exact ih (.congr (.cons h (.cons (.refl e) .nil)))

theorem eq_swap_last (exp : TSig.FunSym) (base a b : GTerm TSig) :
    EquationalEq (towerEq exp) (.func exp [.func exp [base, a], b])
      (.func exp [.func exp [base, b], a]) := by
  have hmem :
      ((GTermPattern.func exp
          [.func exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩] : GTermPattern TSig),
       (GTermPattern.func exp
          [.func exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨1⟩] : GTermPattern TSig))
        ∈ towerEq exp := by
    simp [towerEq]
  have h := EquationalEq.equation hmem
    (fun id => if id.val = 0 then base else if id.val = 1 then a else b)
  simpa using h

theorem eq_rebuild_move_last (exp : TSig.FunSym) (a : GTerm TSig) :
    ∀ (l : List (GTerm TSig)) (base : GTerm TSig),
      EquationalEq (towerEq exp) (rebuild exp base (l ++ [a])) (rebuild exp base (a :: l)) := by
  intro l
  induction l with
  | nil => intro base; exact .refl _
  | cons e es ih =>
      intro base
      have h1 : EquationalEq (towerEq exp)
          (rebuild exp base ((e :: es) ++ [a]))
          (rebuild exp (.func exp [base, e]) (a :: es)) := by
        rw [List.cons_append, rebuild_cons]
        exact ih _
      have h2 : EquationalEq (towerEq exp)
          (rebuild exp (.func exp [base, e]) (a :: es))
          (rebuild exp base (a :: e :: es)) := by
        rw [rebuild_cons, rebuild_cons, rebuild_cons]
        exact eq_rebuild_congr exp es (eq_swap_last exp base e a)
      exact .trans h1 h2

theorem eq_rebuild_sortedInsert (exp : TSig.FunSym) (a : GTerm TSig) :
    ∀ (l : List (GTerm TSig)) (base : GTerm TSig),
      EquationalEq (towerEq exp) (rebuild exp base (l ++ [a]))
        (rebuild exp base (sortedInsert a l)) := by
  intro l
  induction l with
  | nil => intro base; exact .refl _
  | cons y ys ih =>
      intro base
      by_cases hle : le a y
      · rw [sortedInsert, ite_eq_left hle]
        exact eq_rebuild_move_last exp a (y :: ys) base
      · rw [sortedInsert, ite_eq_right hle, List.cons_append, rebuild_cons, rebuild_cons]
        exact ih _

/-! ## The payoff -/

theorem canonTop_exp (exp : TSig.FunSym) (nb ne : GTerm TSig) :
    canonTop exp (.func exp [nb, ne])
      = rebuild exp (spineOf exp nb).1 (sortedInsert ne (spineOf exp nb).2) := by
  simp [canonTop]

theorem towerTop_stays_equal (exp : TSig.FunSym) (f : TSig.FunSym) (args : List (GTerm TSig)) :
    EquationalEq (towerEq exp) (.func f args) (towerTop exp f args) := by
  show EquationalEq (towerEq exp) (.func f args) (canonTop exp (.func f args))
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
    · rw [canonTop, ite_eq_right hf]
      exact .refl _
  · exact .refl _

/-! ## Plumbing: the shapes `spineOf` and `canonTop` leave alone -/

theorem spineOf_ne (exp f : TSig.FunSym) (hf : f ≠ exp) (b e : GTerm TSig) :
    spineOf exp (.func f [b, e]) = (.func f [b, e], []) := by
  simp [spineOf, hf]

theorem spineOf_len (exp f : TSig.FunSym) (args : List (GTerm TSig)) (h : args.length ≠ 2) :
    spineOf exp (.func f args) = (.func f args, []) := by
  match args with
  | [] => rfl
  | [a] => rfl
  | [a, b] => simp at h
  | a :: b :: c :: rest => rfl

theorem canonTop_ne (exp f : TSig.FunSym) (hf : f ≠ exp) (nb ne : GTerm TSig) :
    canonTop exp (.func f [nb, ne]) = .func f [nb, ne] := by
  simp [canonTop, hf]

theorem canonTop_len (exp f : TSig.FunSym) (args : List (GTerm TSig)) (h : args.length ≠ 2) :
    canonTop exp (.func f args) = .func f args := by
  match args with
  | [] => rfl
  | [a] => rfl
  | [a, b] => simp at h
  | a :: b :: c :: rest => rfl

theorem not_expApp_of_len {exp f : TSig.FunSym} {args : List (GTerm TSig)} (h : args.length ≠ 2) :
    ¬ IsApp exp (.func f args) := by
  rintro ⟨b, e, hb⟩
  injection hb with h1 h2
  exact h (by rw [h2]; rfl)

theorem not_expApp_of_ne {exp f : TSig.FunSym} (hf : f ≠ exp) {args : List (GTerm TSig)} :
    ¬ IsApp exp (.func f args) := by
  rintro ⟨b, e, hb⟩
  injection hb with h1 h2
  exact hf h1

theorem not_expApp_fresh {exp : TSig.FunSym} (n : Nat) :
    ¬ IsApp exp (.fresh (TSig := TSig) n) := by
  rintro ⟨b, e, hb⟩; exact GTerm.noConfusion rfl (heq_of_eq hb)

theorem not_expApp_const {exp : TSig.FunSym} (s : String) :
    ¬ IsApp exp (.const (TSig := TSig) s) := by
  rintro ⟨b, e, hb⟩; exact GTerm.noConfusion rfl (heq_of_eq hb)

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

/-- Consequently `rebuild` is injective in its exponent list. -/
theorem rebuild_inj (exp : TSig.FunSym) {base : GTerm TSig} (h : ¬ IsApp exp base)
    {l m : List (GTerm TSig)} (heq : rebuild exp base l = rebuild exp base m) : l = m := by
  have h1 := congrArg (fun p => Prod.snd p) (heq ▸ (spineOf_rebuild exp h l))
  exact (by simpa [spineOf_rebuild exp h m] using h1 : m = l).symm

/-- The head shape `canonTop` leaves alone. -/
theorem not_expApp_func (exp f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ¬ (f = exp ∧ args.length = 2)) : ¬ IsApp exp (GTerm.func f args) := by
  by_cases hlen : args.length = 2
  · exact not_expApp_of_ne (fun hfe => h ⟨hfe, hlen⟩)
  · exact not_expApp_of_len hlen

theorem canonTop_id (exp f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ¬ (f = exp ∧ args.length = 2)) :
    canonTop exp (GTerm.func f args) = GTerm.func f args := by
  by_cases hlen : args.length = 2
  · have hf : f ≠ exp := fun hfe => h ⟨hfe, hlen⟩
    match args, hlen with
    | [a, b], _ => exact canonTop_ne exp f hf a b
  · exact canonTop_len exp f args hlen

/-! ## 4. Canonical terms

Rather than characterizing arbitrary fixed points of `norm (towerTop exp)` directly, we
introduce the structural predicate `Canon` and prove

* `canon_norm`   — `norm (towerTop exp) t` is always `Canon`, hence so is every fixed point;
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

theorem canonList_iff (exp : TSig.FunSym) (l : List (GTerm TSig)) :
    CanonList exp l ↔ ∀ a ∈ l, Canon exp a := by
  induction l with
  | nil => simp [CanonList]
  | cons t ts ih => simp [CanonList, ih]

theorem canon_func (exp f : TSig.FunSym) (args : List (GTerm TSig)) :
    Canon exp (.func f args) ↔
      ((∀ a ∈ args, Canon exp a) ∧ canonTop exp (.func f args) = .func f args) := by
  show (CanonList exp args ∧ _) ↔ _
  rw [canonList_iff]

/-- Canonical terms are fixed points of `norm (towerTop exp)`. -/
theorem canon_norm_eq (exp : TSig.FunSym) :
    ∀ t : GTerm TSig, Canon exp t → norm (towerTop exp) t = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; rfl
  | const s => intro _; rfl
  | func f args ih =>
      intro h
      rw [canon_func] at h
      show towerTop exp f (normList (towerTop exp) args) = _
      simp only [towerTop, normList_eq]
      have hmap : args.map (norm (towerTop exp)) = args := by
        have hc := List.map_congr_left (l := args) (f := norm (towerTop exp)) (g := id)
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
    (exp : TSig.FunSym) {base : GTerm TSig} (hb : Canon exp base) (hnb : ¬ IsApp exp base) :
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
    (exp : TSig.FunSym) (t : GTerm TSig) : Canon exp (norm (towerTop exp) t) := by
  induction t using GTerm.inductionOn with
  | fresh n => exact trivial
  | const s => exact trivial
  | func f args ih =>
      show Canon exp (towerTop exp f (normList (towerTop exp) args))
      simp only [towerTop, normList_eq]
      refine canon_canonTop hanti htot htrans exp f _ ?_
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact ih q hq

/-- A fixed point of `norm (towerTop exp)` is canonical. -/
theorem canon_of_isNormalized
    (hanti : ∀ a b : GTerm TSig, le a b = true → le b a = true → a = b)
    (htot : ∀ a b : GTerm TSig, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : GTerm TSig, le a b = true → le b c = true → le a c = true)
    (exp : TSig.FunSym) {t : GTerm TSig} (h : IsNormalized (towerTop exp) t) : Canon exp t :=
  h ▸ canon_norm hanti htot htrans exp t

/-! ## 5. The `NormalizerCert.output_normal` field -/

/-- **The fixed-point criterion for towers**, as asked for: a sorted tower of normalized
exponents over a normalized, non-`exp` base is a fixed point of `norm (towerTop exp)`. -/
theorem norm_rebuild_of_sorted
    (hanti : ∀ a b : GTerm TSig, le a b = true → le b a = true → a = b)
    (htot : ∀ a b : GTerm TSig, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : GTerm TSig, le a b = true → le b c = true → le a c = true)
    (exp : TSig.FunSym) {base : GTerm TSig} {l : List (GTerm TSig)}
    (hbase : norm (towerTop exp) base = base) (hnb : ¬ IsApp exp base)
    (hl : ∀ e ∈ l, norm (towerTop exp) e = e) (hs : Sorted l) :
    norm (towerTop exp) (rebuild exp base l) = rebuild exp base l :=
  canon_norm_eq exp _
    (canon_rebuild hanti exp (canon_of_isNormalized hanti htot htrans exp hbase) hnb l
      (fun e he => canon_of_isNormalized hanti htot htrans exp (hl e he)) hs)

/-- **`NormalizerCert.output_normal` for `towerTop`**: applied to normalized arguments, `towerTop exp`
returns a term already in normal form. -/
theorem towerTop_output_normal
    (hanti : ∀ a b : GTerm TSig, le a b = true → le b a = true → a = b)
    (htot : ∀ a b : GTerm TSig, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : GTerm TSig, le a b = true → le b c = true → le a c = true)
    (exp f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ∀ a ∈ args, IsNormalized (towerTop exp) a) :
    IsNormalized (towerTop exp) (towerTop exp f args) :=
  canon_norm_eq exp _
    (canon_canonTop hanti htot htrans exp f args
      (fun a ha => canon_of_isNormalized hanti htot htrans exp (h a ha)))

end TamaleanCore.Spine
