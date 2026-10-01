import TamaleanEngine.Theory.ACNormalize
import TamaleanCore.Theory.SpineSpec

/-!
# The spine engine, against the specification — the tower half

`ACNormalize.lean` builds one normalizer `acNorm A` out of a list of spine
declarations; `NormalizationSpec.lean` says what a normalizer has to be.  This file
discharges that obligation for every spec **all of whose declarations are towers**
(`ACSpec.NoAC`), which is what `acTop_cert_of_noAC` says:

    acNorm A s = acNorm A t  ↔  s ≈ t  modulo  A.equations        (A.NoAC)

The genuine AC branch (`baseInBag := true`) is present in `acTop` and is *not* proved
good here; that is the next stage.  Everything that does **not** need `NormalizerCert` is proved
for all branches, unconditionally, and is used by both halves:

* `topShape_acTop` / `topShape_acNorm` — normalization never changes a head or an
  arity.  This is what keeps `clash`'s head and arity disjuncts sound modulo the
  theory, and what `acTop_not_fresh` (no constructor application ever normalizes to an
  atom) and `not_app_acNorm` come from.  The AC branch is covered because its sorted
  bag has at least two elements (`insertAll_bag_length`).
* `acNorm_func_id`, `acNorm_app_of_base` — where normalization is argument-wise, hence
  injective.

The `NormalizerCert` proof is a port of `SpineSpec.lean` §4 with `Spine.canonTop exp` replaced
throughout by `acTop A`, which is what makes it work for a spec declaring *several*
symbols: `Canon A` asks that every node be a fixed point of `acTop A`, not of one
symbol's `canonTop`, and the two are related only branch by branch, through
`acTop_dh`.  Everything genuinely about a single spine — `canon_spine`,
`canon_rebuild`, the tower criterion — is `SpineSpec`'s, used at `exp := d.head`.

Nothing here imports a concrete theory: DH (in the theory library) is a *client* of
this module, not a dependency of it (`DH.dhNorm exp` is by definition
`acNorm (towerSpec₁ exp)`).
-/

namespace TamaleanCore.AC

open TamaleanCore TamaleanCore.Sorted TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-! ### What `declFor` says about a declaration -/

/-- A declaration found for `f` is a declaration *of* `f`. -/
theorem declFor_head (A : ACSpec TSig) {f : TSig.FunSym} {d : SpineDecl TSig}
    (h : A.declFor f = some d) : d.head = f := by
  have := List.find?_some (p := fun d : SpineDecl TSig => d.head = f) h
  simpa using this

/-- A declaration found for `f` is one of `A`'s. -/
theorem declFor_mem (A : ACSpec TSig) {f : TSig.FunSym} {d : SpineDecl TSig}
    (h : A.declFor f = some d) : d ∈ A.decls :=
  List.mem_of_find?_eq_some h

private theorem declFor_of_mem_aux :
    ∀ (l : List (SpineDecl TSig)), l.Pairwise (fun a b => a.head ≠ b.head) →
      ∀ {d : SpineDecl TSig}, d ∈ l → l.find? (fun e => e.head = d.head) = some d
  | [], _, _, hd => by simp at hd
  | e :: es, hp, d, hd => by
      rw [List.pairwise_cons] at hp
      rw [List.find?_cons]
      by_cases he : e.head = d.head
      · rcases List.mem_cons.mp hd with rfl | hmem
        · simp
        · exact absurd he (hp.1 d hmem)
      · rcases List.mem_cons.mp hd with rfl | hmem
        · exact absurd rfl he
        · simpa [he] using declFor_of_mem_aux es hp.2 hmem

/-- Conversely, every declaration of `A` is the one `declFor` finds for its own
symbol.  This is what `decls_nodup` is for. -/
theorem declFor_of_mem (A : ACSpec TSig) {d : SpineDecl TSig} (h : d ∈ A.decls) :
    A.declFor d.head = some d :=
  declFor_of_mem_aux A.decls A.decls_nodup h

/-! ## The normalizer -/

@[simp] theorem acNorm_fresh (A : ACSpec TSig) (n : Nat) :
    acNorm A (.fresh n) = .fresh n := rfl

@[simp] theorem acNorm_const (A : ACSpec TSig) (s : String) :
    acNorm A (.const s) = .const s := rfl

/-- `acNorm` normalizes the arguments and then calls `acTop`. -/
@[simp] theorem acNorm_func (A : ACSpec TSig) (f : TSig.FunSym) (args : List (GTerm TSig)) :
    acNorm A (.func f args) = acTop A f (args.map (acNorm A)) := by
  show norm (acTop A) (.func f args) = acTop A f (args.map (norm (acTop A)))
  simp only [norm, normList_eq]

/-! ## The equations a spine theory denotes -/

/-- The tower equation of a declaration is one of its spec's equations. -/
theorem towerEq_subset (A : ACSpec TSig) {d : SpineDecl TSig} (hd : d ∈ A.decls) :
    Spine.towerEq d.head ⊆ A.equations := by
  intro x hx
  rw [ACSpec.equations, List.mem_flatMap]
  exact ⟨d, hd, by rw [SpineDecl.equations]; exact List.mem_append_left _ hx⟩

/-! ## The three specifications that matter -/

@[simp] theorem ACSpec.empty_equations :
    (ACSpec.empty TSig).equations = ([] : Equations TSig) := rfl

theorem acTop_empty : acTop (ACSpec.empty TSig) = freeNorm TSig := by
  funext f args; rfl

@[simp] theorem acNorm_empty (t : GTerm TSig) : acNorm (ACSpec.empty TSig) t = t := by
  show norm (acTop (ACSpec.empty TSig)) t = t
  rw [acTop_empty]; exact norm_freeNorm t

/-- `towerSpec₁ exp` declares exactly `exp`.  The orientation `exp = f` is the one that
`List.find?`'s `Bool` test reduces to. -/
theorem declFor_towerSpec₁ (exp f : TSig.FunSym) :
    (towerSpec₁ exp).declFor f = if exp = f then some ⟨exp, false⟩ else none := by
  by_cases h : exp = f <;> simp [ACSpec.declFor, towerSpec₁, h]

theorem declFor_towerSpec₁_self (exp : TSig.FunSym) :
    (towerSpec₁ exp).declFor exp = some ⟨exp, false⟩ := by
  simp [declFor_towerSpec₁]

theorem declFor_acSpec₁ (f g : TSig.FunSym) :
    (acSpec₁ f).declFor g = if f = g then some ⟨f, true⟩ else none := by
  by_cases h : f = g <;> simp [ACSpec.declFor, acSpec₁, h]

/-! ## The shape of `acTop`, branch by branch

These are what every downstream lemma is proved through; none of them needs `NormalizerCert`. -/

/-- An undeclared head is untouched. -/
theorem acTop_none (A : ACSpec TSig) (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : A.declFor f = none) : acTop A f args = .func f args := by
  simp only [acTop, h]

/-- Any arity but two is untouched. -/
theorem acTop_len (A : ACSpec TSig) (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : args.length ≠ 2) : acTop A f args = .func f args := by
  cases hd : A.declFor f with
  | none => exact acTop_none A f args hd
  | some d =>
      match args with
      | [] => simp only [acTop, hd]
      | [_] => simp only [acTop, hd]
      | [_, _] => simp at h
      | _ :: _ :: _ :: _ => simp only [acTop, hd]

/-- The two inert cases together. -/
theorem acTop_id (A : ACSpec TSig) (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : A.declFor f = none ∨ args.length ≠ 2) : acTop A f args = .func f args := by
  rcases h with h | h
  · exact acTop_none A f args h
  · exact acTop_len A f args h

/-- **The tower branch is literally `Spine.canonTop`.**  This is the equation the tower
bridge and every `baseInBag = false` proof go through. -/
theorem acTop_dh (A : ACSpec TSig) {f : TSig.FunSym} {d : SpineDecl TSig}
    (hd : A.declFor f = some d) (hno : d.baseInBag = false) (b e : GTerm TSig) :
    acTop A f [b, e] = Spine.canonTop f (.func f [b, e]) := by
  simp only [acTop, hd, hno, Bool.false_eq_true, ite_false]

private theorem exists_two_cons {α : Type _} :
    ∀ {l : List α}, 2 ≤ l.length → ∃ c x cs, l = c :: x :: cs
  | [], h => by simp at h
  | [_], h => by simp at h
  | c :: x :: cs, _ => ⟨c, x, cs, rfl⟩

/-- The bag of a term is never empty, so the sorted union of two bags has at least two
elements — which is why the AC branch's `[]` case is unreachable. -/
theorem insertAll_bag_length (f : TSig.FunSym) (b e : GTerm TSig) :
    2 ≤ (insertAll (bag f b ++ bag f e) []).length := by
  rw [insertAll_length]
  simp only [bag, List.length_append, List.length_cons]
  omega

/-- **The AC branch**, with the empty case eliminated: the canonical form is a genuine
binary application of `f` over the sorted bag. -/
theorem acTop_ac (A : ACSpec TSig) {f : TSig.FunSym} {d : SpineDecl TSig}
    (hd : A.declFor f = some d) (hac : d.baseInBag = true) (b e : GTerm TSig) :
    ∃ c x cs, insertAll (bag f b ++ bag f e) [] = c :: x :: cs ∧
      acTop A f [b, e] = Spine.rebuild f c (x :: cs) := by
  obtain ⟨c, x, cs, hm⟩ := exists_two_cons (insertAll_bag_length f b e)
  refine ⟨c, x, cs, hm, ?_⟩
  simp only [acTop, hd, hac, ite_true, hm]

/-! ## The bridge to the one-symbol tower normalizer

`Spine.towerTop exp` is the one-symbol tower normalizing constructor (the one the DH
normalizer used to call at every node).  At `towerSpec₁ exp` the engine computes exactly that — but **not**
definitionally at a variable head: `declFor` tests a `Bool` predicate through
`List.find?` while `canonTop` tests `if f = exp` through a `Decidable` instance, and
those are not definitionally equal until `f` is known.  Hence a theorem, proved by
`funext` and the two inert-shape lemmas. -/

/-- **The tower bridge.**  At the one-tower-declaration spec the engine's constructor *is*
`Spine.towerTop`. -/
theorem acTop_towerSpec₁ (exp : TSig.FunSym) : acTop (towerSpec₁ exp) = Spine.towerTop exp := by
  funext f args
  show acTop (towerSpec₁ exp) f args = Spine.canonTop exp (.func f args)
  by_cases hlen : args.length = 2
  · match args, hlen with
    | [b, e], _ =>
        by_cases hf : exp = f
        · subst hf
          rw [acTop_dh (towerSpec₁ exp) (declFor_towerSpec₁_self exp) rfl b e]
        · rw [acTop_none _ _ _ (by rw [declFor_towerSpec₁]; simp [hf]),
            Spine.canonTop_ne exp f (fun h => hf h.symm) b e]
  · rw [acTop_len _ _ _ hlen, Spine.canonTop_len exp f args hlen]

/-- …and hence the engine's normalizer is the tower normalizer. -/
theorem acNorm_towerSpec₁ (exp : TSig.FunSym) :
    acNorm (towerSpec₁ exp) = norm (Spine.towerTop exp) :=
  congrArg norm (acTop_towerSpec₁ exp)

end TamaleanCore.AC

namespace TamaleanCore.AC

open TamaleanCore TamaleanCore.TermOrder TamaleanCore.Sorted TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-- **`A` declares no genuine AC symbol** — every declaration is a tower.  This is the
half of the engine certified here; lifting it is the next stage. -/
def ACSpec.NoAC (A : ACSpec TSig) : Prop := ∀ d ∈ A.decls, d.baseInBag = false

/-- A one-tower-symbol spec declares no AC symbol. -/
theorem noAC_towerSpec₁ (exp : TSig.FunSym) : (towerSpec₁ exp).NoAC := by
  simp [ACSpec.NoAC, towerSpec₁]

/-! ## §A  Shapes: what holds in *every* branch, with no `NormalizerCert` -/

private theorem sortedInsert_isCons (x : GTerm TSig) :
    ∀ l : List (GTerm TSig), ∃ y ys, sortedInsert x l = y :: ys
  | [] => ⟨x, [], rfl⟩
  | c :: cs => by
      rw [sortedInsert_cons]
      by_cases h : le x c
      · exact ⟨x, c :: cs, by rw [ite_eq_left h]⟩
      · exact ⟨c, sortedInsert x cs, by rw [ite_eq_right h]⟩

private theorem rebuild_cons_isApp (f : TSig.FunSym) :
    ∀ (l : List (GTerm TSig)) (base x : GTerm TSig),
      ∃ a b, Spine.rebuild f base (x :: l) = GTerm.func f [a, b]
  | [], base, x => ⟨base, x, rfl⟩
  | y :: ys, base, x => by
      rw [Spine.rebuild_cons]
      exact rebuild_cons_isApp f ys _ y

/-- `Spine.IsApp`, read off `Spine.topShape`. -/
theorem isApp_iff_topShape {f : TSig.FunSym} {t : GTerm TSig} :
    Spine.IsApp f t ↔ Spine.topShape t = some (f, 2) := by
  constructor
  · rintro ⟨a, b, rfl⟩; rfl
  · intro h
    match t with
    | .fresh _ => simp [Spine.topShape] at h
    | .const _ => simp [Spine.topShape] at h
    | .func g args =>
        simp only [Spine.topShape, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, hlen⟩ := h
        match args, hlen with
        | [a, b], _ => exact ⟨a, b, rfl⟩

/-- **`acTop` never changes the head or the arity.**  All three branches: the inert
ones by inspection, the tower branch because `sortedInsert` returns a non-empty list,
the AC branch because the sorted bag has at least two elements. -/
theorem topShape_acTop (A : ACSpec TSig) (f : TSig.FunSym) (args : List (GTerm TSig)) :
    Spine.topShape (acTop A f args) = some (f, args.length) := by
  cases hd : A.declFor f with
  | none => rw [acTop_none A f args hd]; rfl
  | some d =>
      by_cases hlen : args.length = 2
      · match args, hlen with
        | [b, e], _ =>
            cases hac : d.baseInBag with
            | false =>
                rw [acTop_dh A hd hac, Spine.canonTop_exp]
                obtain ⟨y, ys, hy⟩ := sortedInsert_isCons e (Spine.spineOf f b).2
                rw [hy]
                obtain ⟨u, v, huv⟩ := rebuild_cons_isApp f ys (Spine.spineOf f b).1 y
                rw [huv]
                rfl
            | true =>
                obtain ⟨c, x, cs, _, hac'⟩ := acTop_ac A hd hac b e
                rw [hac']
                obtain ⟨u, v, huv⟩ := rebuild_cons_isApp f cs c x
                rw [huv]
                rfl
      · rw [acTop_len A f args hlen]; rfl

/-- **Normalization preserves the top shape.** -/
theorem topShape_acNorm (A : ACSpec TSig) (t : GTerm TSig) :
    Spine.topShape (acNorm A t) = Spine.topShape t := by
  cases t with
  | fresh n => rfl
  | const s => rfl
  | func f args =>
      rw [acNorm_func, topShape_acTop, List.length_map]
      rfl

/-- **No constructor application normalizes to an atom.**  This is
`GTheory.normFunc_not_fresh` for every spine theory, AC branch included. -/
theorem acTop_not_fresh (A : ACSpec TSig) (f : TSig.FunSym) (args : List (GTerm TSig)) :
    ¬ (acTop A f args).IsFresh := by
  have h := topShape_acTop A f args
  cases hc : acTop A f args with
  | fresh n => rw [hc] at h; simp [Spine.topShape] at h
  | const s => exact id
  | func g gs => exact id

/-- …and hence `acNorm` never turns an application into an atom either. -/
theorem acNorm_not_fresh (A : ACSpec TSig) (f : TSig.FunSym) (args : List (GTerm TSig)) :
    ¬ (acNorm A (.func f args)).IsFresh := by
  rw [acNorm_func]; exact acTop_not_fresh A f _

/-- Normalizing preserves "is not a binary `f` application", for any `f`. -/
theorem not_app_acNorm (A : ACSpec TSig) (f : TSig.FunSym) {t : GTerm TSig}
    (h : ¬ Spine.IsApp f t) : ¬ Spine.IsApp f (acNorm A t) := by
  rw [isApp_iff_topShape, topShape_acNorm]
  rwa [isApp_iff_topShape] at h

/-! ## §B  Where normalization is argument-wise -/

/-- Away from a declared binary head, `acNorm` distributes over arguments — hence is
injective there. -/
theorem acNorm_func_id (A : ACSpec TSig) (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : A.declFor f = none ∨ args.length ≠ 2) :
    acNorm A (.func f args) = .func f (args.map (acNorm A)) := by
  rw [acNorm_func, acTop_id A f _ (by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by rwa [List.length_map]))]

/-- The tower branch, unfolded once: a spine application normalizes to the base's
spine with the second argument inserted. -/
theorem acNorm_app (A : ACSpec TSig) {f : TSig.FunSym} {d : SpineDecl TSig}
    (hd : A.declFor f = some d) (hno : d.baseInBag = false) (X Y : GTerm TSig) :
    acNorm A (.func f [X, Y]) =
      Spine.rebuild f (Spine.spineOf f (acNorm A X)).1
        (sortedInsert (acNorm A Y) (Spine.spineOf f (acNorm A X)).2) := by
  rw [acNorm_func, List.map_cons, List.map_cons, List.map_nil, acTop_dh A hd hno,
    Spine.canonTop_exp]

/-- **When the base cannot itself be a spine, normalization merges nothing**, so it is
argument-wise at a declared head too — the generic `DH.dhNorm_exp_of_base`. -/
theorem acNorm_app_of_base (A : ACSpec TSig) {f : TSig.FunSym} {d : SpineDecl TSig}
    (hd : A.declFor f = some d) (hno : d.baseInBag = false) (X Y : GTerm TSig)
    (h : ¬ Spine.IsApp f (acNorm A X)) :
    acNorm A (.func f [X, Y]) = .func f [acNorm A X, acNorm A Y] := by
  rw [acNorm_app A hd hno, Spine.spineOf_of_not_expApp f h]
  rfl

/-! ## §B′  What one genuine AC declaration proves

A declaration with `baseInBag = true` contributes *both* of its symbol's equations: the
tower equation `f(f(x,y),z) = f(f(x,z),y)` (already `Spine.towerEq`) and commutativity
`f(x,y) = f(y,x)`.  Between them they generate associativity — `eq_assoc` — and hence
"the value of a left comb depends only on the multiset of its elements"
(`eq_comb_perm`), which is exactly the identification `acTop`'s AC branch performs.

Nothing in this section mentions normalization; it is pure equational reasoning at one
declared head, and it is what `NormalizerCert.stays_equal` is discharged with. -/

/-- Rebuilding on top of a rebuild appends the two lists. -/
theorem rebuild_append (f : TSig.FunSym) (base : GTerm TSig) (l m : List (GTerm TSig)) :
    Spine.rebuild f (Spine.rebuild f base l) m = Spine.rebuild f base (l ++ m) := by
  simp [Spine.rebuild, List.foldl_append]

/-- `rebuild` is a congruence in its base — `Spine.eq_rebuild_congr` for an arbitrary
theory rather than `towerEq` alone. -/
theorem eq_rebuild_congr (E : Equations TSig) (f : TSig.FunSym) {s t : GTerm TSig} :
    ∀ l : List (GTerm TSig), EquationalEq E s t →
      EquationalEq E (Spine.rebuild f s l) (Spine.rebuild f t l) := by
  intro l
  induction l generalizing s t with
  | nil => intro h; exact h
  | cons e es ih =>
      intro h
      rw [Spine.rebuild_cons, Spine.rebuild_cons]
      exact ih (.congr (.cons h (.cons (.refl e) .nil)))

/-- Commutativity is one of the spec's equations, for a `baseInBag` declaration. -/
theorem commEq_mem (A : ACSpec TSig) {d : SpineDecl TSig} (hdm : d ∈ A.decls)
    (hac : d.baseInBag = true) :
    ((GTermPattern.func d.head [.metaVar ⟨0⟩, .metaVar ⟨1⟩] : GTermPattern TSig),
      (GTermPattern.func d.head [.metaVar ⟨1⟩, .metaVar ⟨0⟩] : GTermPattern TSig))
      ∈ A.equations := by
  rw [ACSpec.equations, List.mem_flatMap]
  refine ⟨d, hdm, ?_⟩
  rw [SpineDecl.equations, hac]
  simp

/-- **Commutativity**, as an instance of that equation. -/
theorem eq_comm (A : ACSpec TSig) {d : SpineDecl TSig} (hdm : d ∈ A.decls)
    (hac : d.baseInBag = true) (a b : GTerm TSig) :
    EquationalEq A.equations (.func d.head [a, b]) (.func d.head [b, a]) := by
  have h := EquationalEq.equation (commEq_mem A hdm hac)
    (fun id => if id.val = 0 then a else b)
  simpa using h

/-- **The tower equation**, at any declaration of `A`. -/
theorem eq_tower (A : ACSpec TSig) {d : SpineDecl TSig} (hdm : d ∈ A.decls)
    (base a b : GTerm TSig) :
    EquationalEq A.equations (.func d.head [.func d.head [base, a], b])
      (.func d.head [.func d.head [base, b], a]) :=
  EquationalEq.mono (towerEq_subset A hdm) (Spine.eq_swap_last d.head base a b)

/-- **Associativity**, derived: `f(x,f(y,z)) ≈ f(f(y,z),x) ≈ f(f(y,x),z) ≈ f(f(x,y),z)` —
commutativity, the tower equation, then commutativity under a congruence. -/
theorem eq_assoc (A : ACSpec TSig) {d : SpineDecl TSig} (hdm : d ∈ A.decls)
    (hac : d.baseInBag = true) (x y z : GTerm TSig) :
    EquationalEq A.equations (.func d.head [x, .func d.head [y, z]])
      (.func d.head [.func d.head [x, y], z]) :=
  .trans (eq_comm A hdm hac x (.func d.head [y, z]))
    (.trans (eq_tower A hdm y z x)
      (.congr (.cons (eq_comm A hdm hac y x) (.cons (.refl z) .nil))))

/-- **Flattening on the right**: a right argument that is itself a comb can be spliced
into the left comb.  Induction on the list from the right, each step an associativity. -/
theorem eq_flatten_right (A : ACSpec TSig) {d : SpineDecl TSig} (hdm : d ∈ A.decls)
    (hac : d.baseInBag = true) (X c : GTerm TSig) :
    ∀ cs : List (GTerm TSig),
      EquationalEq A.equations (.func d.head [X, Spine.rebuild d.head c cs])
        (Spine.rebuild d.head X (c :: cs)) := by
  intro cs
  induction cs using Spine.snocRec with
  | nil => exact .refl _
  | snoc l a ih =>
      rw [Spine.rebuild_append_one, ← List.cons_append, Spine.rebuild_append_one]
      exact .trans (eq_assoc A hdm hac X (Spine.rebuild d.head c l) a)
        (.congr (.cons ih (.cons (.refl a) .nil)))

private theorem eq_comb_cons (A : ACSpec TSig) {d : SpineDecl TSig} (hdm : d ∈ A.decls)
    (hac : d.baseInBag = true) (x : GTerm TSig) :
    ∀ l m : List (GTerm TSig), l.Perm m →
      EquationalEq A.equations (comb d.head l) (comb d.head m) →
      EquationalEq A.equations (comb d.head (x :: l)) (comb d.head (x :: m)) := by
  intro l m hp hcomb
  match l, m with
  | [], [] => exact .refl _
  | [], z :: m' => exact absurd hp.length_eq (by simp)
  | y :: l', [] => exact absurd hp.length_eq (by simp)
  | y :: l', z :: m' =>
      have h1 := eq_flatten_right A hdm hac x y l'
      have h3 := eq_flatten_right A hdm hac x z m'
      have h2 : EquationalEq A.equations
          (.func d.head [x, comb d.head (y :: l')])
          (.func d.head [x, comb d.head (z :: m')]) :=
        .congr (.cons (.refl x) (.cons hcomb .nil))
      exact h1.symm.trans (h2.trans h3)

/-- **The payoff of §B′**: permuting a comb's elements is derivable.  The `swap` case is
one commutativity under `rebuild`; the `cons` case is `eq_flatten_right` on both sides
with a congruence between. -/
theorem eq_comb_perm (A : ACSpec TSig) {d : SpineDecl TSig} (hdm : d ∈ A.decls)
    (hac : d.baseInBag = true) {l m : List (GTerm TSig)} (h : l.Perm m) :
    EquationalEq A.equations (comb d.head l) (comb d.head m) := by
  induction h with
  | nil => exact .refl _
  | cons x hp ih => exact eq_comb_cons A hdm hac x _ _ hp ih
  | swap x y l =>
      show EquationalEq _ (Spine.rebuild d.head y (x :: l)) (Spine.rebuild d.head x (y :: l))
      rw [Spine.rebuild_cons, Spine.rebuild_cons]
      exact eq_rebuild_congr A.equations d.head l (eq_comm A hdm hac y x)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## §C  Canonical terms for a whole specification

`SpineSpec.Canon exp` asks that every node be a fixed point of `Spine.canonTop exp`.
With several declarations the invariant has to be about `acTop A` itself, so the §4
development is redone here — the single-spine content (`canon_spine`'s sortedness,
`canon_rebuild`'s tower criterion) is the same argument, now reached through
`acTop_dh` rather than directly. -/

mutual

/-- `t` is built entirely out of `acTop A`-fixed applications. -/
def Canon (A : ACSpec TSig) : GTerm TSig → Prop
  | .fresh _ => True
  | .const _ => True
  | .func f args => CanonList A args ∧ acTop A f args = .func f args

/-- `Canon` on every element of a list. -/
def CanonList (A : ACSpec TSig) : List (GTerm TSig) → Prop
  | [] => True
  | t :: ts => Canon A t ∧ CanonList A ts

end

theorem canonList_iff (A : ACSpec TSig) (l : List (GTerm TSig)) :
    CanonList A l ↔ ∀ a ∈ l, Canon A a := by
  induction l with
  | nil => simp [CanonList]
  | cons t ts ih => simp [CanonList, ih]

theorem canon_func (A : ACSpec TSig) (f : TSig.FunSym) (args : List (GTerm TSig)) :
    Canon A (.func f args) ↔
      ((∀ a ∈ args, Canon A a) ∧ acTop A f args = .func f args) := by
  show (CanonList A args ∧ _) ↔ _
  rw [canonList_iff]

/-- Canonical terms are fixed points of `acNorm A`. -/
theorem canon_norm_eq (A : ACSpec TSig) :
    ∀ t : GTerm TSig, Canon A t → acNorm A t = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; rfl
  | const s => intro _; rfl
  | func f args ih =>
      intro h
      rw [canon_func] at h
      rw [acNorm_func]
      have hmap : args.map (acNorm A) = args := by
        have hc := List.map_congr_left (l := args) (f := acNorm A) (g := id)
          (fun a ha => ih a ha (h.1 a ha))
        simpa using hc
      rw [hmap]
      exact h.2

/-- The spine of a canonical term at a declared tower symbol: canonical base,
canonical and sorted bag.  `SpineSpec.canon_spine`, reached through `acTop_dh`. -/
theorem canon_spine (A : ACSpec TSig) {d : SpineDecl TSig}
    (hd : A.declFor d.head = some d) (hno : d.baseInBag = false) :
    ∀ t : GTerm TSig, Canon A t →
      Canon A (Spine.spineOf d.head t).1 ∧
        (∀ e ∈ (Spine.spineOf d.head t).2, Canon A e) ∧
        Sorted (Spine.spineOf d.head t).2 := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro h
      rw [Spine.spineOf_of_not_expApp d.head (Spine.not_expApp_fresh n)]
      exact ⟨h, by simp, sorted_nil⟩
  | const s =>
      intro h
      rw [Spine.spineOf_of_not_expApp d.head (Spine.not_expApp_const s)]
      exact ⟨h, by simp, sorted_nil⟩
  | func f args ih =>
      by_cases hl : args.length = 2
      · match args, hl, ih with
        | [a, b], _, ih =>
            by_cases hf : f = d.head
            · subst hf
              intro h
              rw [canon_func] at h
              have hca : Canon A a := h.1 a (by simp)
              have hcb : Canon A b := h.1 b (by simp)
              obtain ⟨hbase, hes, hsorted⟩ := ih a (by simp) hca
              have htop : Spine.canonTop d.head (.func d.head [a, b])
                  = .func d.head [a, b] := by
                rw [← acTop_dh A hd hno a b]; exact h.2
              have hins : sortedInsert b (Spine.spineOf d.head a).2
                  = (Spine.spineOf d.head a).2 ++ [b] := by
                refine Spine.rebuild_inj d.head
                  (Spine.spineOf_fst_not_expApp d.head a) ?_
                rw [← Spine.canonTop_exp, htop, Spine.rebuild_append_one,
                  Spine.rebuild_spineOf]
              rw [Spine.spineOf_exp]
              refine ⟨hbase, ?_, ?_⟩
              · intro e he
                rcases List.mem_append.mp he with h' | h'
                · exact hes e h'
                · rw [List.mem_singleton.mp h']; exact hcb
              · rw [← hins]
                exact sortedInsert_sorted le_total le_trans' b hsorted
            · intro h
              rw [Spine.spineOf_ne d.head f hf]
              exact ⟨h, by simp, sorted_nil⟩
      · intro h
        rw [Spine.spineOf_len d.head f args hl]
        exact ⟨h, by simp, sorted_nil⟩

/-- **The fixed-point criterion for towers**, in `Canon A` form: a sorted tower of
canonical elements over a canonical, non-spine base is canonical. -/
theorem canon_rebuild (A : ACSpec TSig) {d : SpineDecl TSig}
    (hd : A.declFor d.head = some d) (hno : d.baseInBag = false)
    {base : GTerm TSig} (hb : Canon A base) (hnb : ¬ Spine.IsApp d.head base) :
    ∀ l : List (GTerm TSig), (∀ e ∈ l, Canon A e) → Sorted l →
      Canon A (Spine.rebuild d.head base l) := by
  intro l
  induction l using Spine.snocRec with
  | nil => intro _ _; exact hb
  | snoc l a ih =>
      intro hce hs
      have hs' := sorted_append_one.mp hs
      have hcl : ∀ e ∈ l, Canon A e := fun e he => hce e (by simp [he])
      have hca : Canon A a := hce a (by simp)
      have hR : Canon A (Spine.rebuild d.head base l) := ih hcl hs'.1
      rw [Spine.rebuild_append_one, canon_func]
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with h | h
        · exact h ▸ hR
        · rw [List.mem_singleton.mp h]; exact hca
      · rw [acTop_dh A hd hno, Spine.canonTop_exp, Spine.spineOf_rebuild d.head hnb,
          sortedInsert_eq_append le_antisymm' hs'.1 hs'.2, Spine.rebuild_append_one]

/-! ### The AC branch

At a `baseInBag` symbol the invariant is about the whole **bag** rather than the spine's
list: a canonical term's bag is sorted and its elements are canonical and not themselves
applications of that symbol.  `canon_bag_ac` is what makes the AC branch's fixed points
legible, and `canon_rebuild_ac` its converse — together they are the AC analogue of
`canon_spine`/`canon_rebuild`. -/

/-- A term that is not an application of `f` is its own bag. -/
theorem bag_of_not_app (f : TSig.FunSym) {t : GTerm TSig} (h : ¬ Spine.IsApp f t) :
    bag f t = [t] := by
  rw [bag, Spine.spineOf_of_not_expApp f h]

/-- **The AC invariant.**  At a declared AC symbol, the bag of a canonical term is
sorted, and each of its elements is canonical and not an `f`-application.

The step case is where the fixed-point hypothesis is spent: `acTop_ac` writes the
canonical `f(a,b)` as `rebuild f c (x :: cs)` over the sorted union of the two
sub-bags, `rebuild_inj`'s companion `spineOf_rebuild` then reads that very list back
off as the bag — legitimately, because the union's elements come from the sub-bags,
which the induction hypothesis says are not `f`-applications. -/
theorem canon_bag_ac (A : ACSpec TSig) {f : TSig.FunSym} {d : SpineDecl TSig}
    (hd : A.declFor f = some d) (hac : d.baseInBag = true) :
    ∀ t : GTerm TSig, Canon A t →
      Sorted (bag f t) ∧ ∀ u ∈ bag f t, Canon A u ∧ ¬ Spine.IsApp f u := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro h
      have hna : ¬ Spine.IsApp f (GTerm.fresh (TSig := TSig) n) := Spine.not_expApp_fresh n
      rw [bag_of_not_app f hna]
      exact ⟨by simp [Sorted], by
        intro u hu; rw [List.mem_singleton.mp hu]; exact ⟨h, hna⟩⟩
  | const s =>
      intro h
      have hna : ¬ Spine.IsApp f (GTerm.const (TSig := TSig) s) := Spine.not_expApp_const s
      rw [bag_of_not_app f hna]
      exact ⟨by simp [Sorted], by
        intro u hu; rw [List.mem_singleton.mp hu]; exact ⟨h, hna⟩⟩
  | func g args ih =>
      by_cases hg : g = f ∧ args.length = 2
      · obtain ⟨hgf, hlen⟩ := hg
        match args, hlen, ih with
        | [a, b], _, ih =>
            intro h
            rw [hgf] at h ⊢
            rw [canon_func] at h
            obtain ⟨c, x, cs, hins, htop⟩ := acTop_ac A hd hac a b
            have heq : (GTerm.func f [a, b] : GTerm TSig) = Spine.rebuild f c (x :: cs) := by
              rw [← h.2]; exact htop
            have iha := ih a (by simp) (h.1 a (by simp))
            have ihb := ih b (by simp) (h.1 b (by simp))
            have hmem : ∀ u ∈ insertAll (bag f a ++ bag f b) [],
                Canon A u ∧ ¬ Spine.IsApp f u := by
              intro u hu
              rcases mem_insertAll.mp hu with hu' | hu'
              · rcases List.mem_append.mp hu' with hu'' | hu''
                · exact iha.2 u hu''
                · exact ihb.2 u hu''
              · simp at hu'
            have hc : ¬ Spine.IsApp f c := (hmem c (by rw [hins]; simp)).2
            have hbag : bag f (GTerm.func f [a, b]) = c :: x :: cs := by
              rw [bag, heq, Spine.spineOf_rebuild f hc]
            rw [hbag, ← hins]
            exact ⟨insertAll_sorted _ sorted_nil, hmem⟩
      · intro h
        have hna : ¬ Spine.IsApp f (GTerm.func g args) := Spine.not_expApp_func f g args hg
        rw [bag_of_not_app f hna]
        exact ⟨by simp [Sorted], by
          intro u hu; rw [List.mem_singleton.mp hu]; exact ⟨h, hna⟩⟩

/-- **The fixed-point criterion for AC symbols**: a comb over a sorted bag of canonical,
non-`f`-headed elements is canonical.  Each step re-derives the fixed-point equation by
computing `acTop` on a bag that is *already* sorted, where `insertAll` is the identity
(`insertAll_of_sorted`). -/
theorem canon_rebuild_ac (A : ACSpec TSig) {f : TSig.FunSym} {d : SpineDecl TSig}
    (hd : A.declFor f = some d) (hac : d.baseInBag = true)
    {c : GTerm TSig} (hc : Canon A c) (hnc : ¬ Spine.IsApp f c) :
    ∀ l : List (GTerm TSig), (∀ u ∈ l, Canon A u ∧ ¬ Spine.IsApp f u) → Sorted (c :: l) →
      Canon A (Spine.rebuild f c l) := by
  intro l
  induction l using Spine.snocRec with
  | nil => intro _ _; exact hc
  | snoc l a ih =>
      intro hcl hs
      have hsl : Sorted (c :: l) := ((sorted_append_one (l := c :: l) (a := a)).mp hs).1
      have hca : Canon A a ∧ ¬ Spine.IsApp f a := hcl a (by simp)
      have hR : Canon A (Spine.rebuild f c l) :=
        ih (fun u hu => hcl u (by simp [hu])) hsl
      have hbagR : bag f (Spine.rebuild f c l) = c :: l := by
        rw [bag, Spine.spineOf_rebuild f hnc]
      have hval : acTop A f [Spine.rebuild f c l, a] = Spine.rebuild f c (l ++ [a]) := by
        obtain ⟨c₀, x₀, cs₀, hins, htop⟩ := acTop_ac A hd hac (Spine.rebuild f c l) a
        have hlist : insertAll (bag f (Spine.rebuild f c l) ++ bag f a) []
            = c :: (l ++ [a]) := by
          rw [hbagR, bag_of_not_app f hca.2]
          exact insertAll_of_sorted hs
        rw [hlist] at hins
        obtain ⟨hhd, htl⟩ := List.cons_eq_cons.mp hins
        rw [htop, ← hhd, ← htl]
      rw [Spine.rebuild_append_one, canon_func]
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with h | h
        · exact h ▸ hR
        · rw [List.mem_singleton.mp h]; exact hca.1
      · rw [hval, Spine.rebuild_append_one]

/-- **The bag of an AC normal form** is the sorted union of its arguments' bags — the
computation rule the `equations_agree` proof runs on. -/
theorem bag_acTop_ac (A : ACSpec TSig) {f : TSig.FunSym} {d : SpineDecl TSig}
    (hd : A.declFor f = some d) (hac : d.baseInBag = true) {b e : GTerm TSig}
    (hb : Canon A b) (he : Canon A e) :
    bag f (acTop A f [b, e]) = insertAll (bag f b ++ bag f e) [] := by
  obtain ⟨c, x, cs, hins, htop⟩ := acTop_ac A hd hac b e
  have hmem : ∀ u ∈ insertAll (bag f b ++ bag f e) [], ¬ Spine.IsApp f u := by
    intro u hu
    rcases mem_insertAll.mp hu with hu' | hu'
    · rcases List.mem_append.mp hu' with hu'' | hu''
      · exact ((canon_bag_ac A hd hac b hb).2 u hu'').2
      · exact ((canon_bag_ac A hd hac e he).2 u hu'').2
    · simp at hu'
  have hc : ¬ Spine.IsApp f c := hmem c (by rw [hins]; simp)
  rw [htop, bag, Spine.spineOf_rebuild f hc]
  exact hins.symm

/-- `acTop A` on canonical arguments produces a canonical term. -/
theorem canon_acTop (A : ACSpec TSig) (f : TSig.FunSym)
    (args : List (GTerm TSig)) (hc : ∀ a ∈ args, Canon A a) : Canon A (acTop A f args) := by
  cases hdf : A.declFor f with
  | none =>
      rw [acTop_none A f args hdf, canon_func]
      exact ⟨hc, acTop_none A f args hdf⟩
  | some d =>
      by_cases hlen : args.length = 2
      · match args, hlen, hc with
        | [a, b], _, hc =>
            cases hac : d.baseInBag with
            | false =>
                have hhead : d.head = f := declFor_head A hdf
                subst hhead
                rw [acTop_dh A hdf hac, Spine.canonTop_exp]
                obtain ⟨hbase, hes, hsorted⟩ := canon_spine A hdf hac a (hc a (by simp))
                refine canon_rebuild A hdf hac hbase
                  (Spine.spineOf_fst_not_expApp d.head a) _ ?_ ?_
                · intro e he
                  rcases sortedInsert_mem he with h' | h'
                  · rw [h']; exact hc b (by simp)
                  · exact hes e h'
                · exact sortedInsert_sorted le_total le_trans' b hsorted
            | true =>
                obtain ⟨c, x, cs, hins, htop⟩ := acTop_ac A hdf hac a b
                have hmem : ∀ u ∈ insertAll (bag f a ++ bag f b) [],
                    Canon A u ∧ ¬ Spine.IsApp f u := by
                  intro u hu
                  rcases mem_insertAll.mp hu with hu' | hu'
                  · rcases List.mem_append.mp hu' with hu'' | hu''
                    · exact (canon_bag_ac A hdf hac a (hc a (by simp))).2 u hu''
                    · exact (canon_bag_ac A hdf hac b (hc b (by simp))).2 u hu''
                  · simp at hu'
                have hsorted : Sorted (insertAll (bag f a ++ bag f b) []) :=
                  insertAll_sorted _ sorted_nil
                rw [hins] at hmem hsorted
                rw [htop]
                exact canon_rebuild_ac A hdf hac (hmem c (by simp)).1 (hmem c (by simp)).2
                  (x :: cs) (fun u hu => hmem u (by simp [hu])) hsorted
      · rw [acTop_len A f args hlen, canon_func]
        exact ⟨hc, acTop_len A f args hlen⟩

/-- Every normal form is canonical. -/
theorem canon_acNorm (A : ACSpec TSig) (t : GTerm TSig) :
    Canon A (acNorm A t) := by
  induction t using GTerm.inductionOn with
  | fresh n => exact trivial
  | const s => exact trivial
  | func f args ih =>
      rw [acNorm_func]
      refine canon_acTop A f _ ?_
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact ih q hq

/-- A fixed point of `acNorm A` is canonical. -/
theorem canon_of_isNormalized (A : ACSpec TSig) {t : GTerm TSig}
    (h : IsNormalized (acTop A) t) : Canon A t :=
  h ▸ canon_acNorm A t

/-! ## §D  The three `NormalizerCert` fields -/

/-- `norm`'s value on a two-level tower, in flattened form: the base's spine with the
two exponents inserted.  Both sides of the tower equation reduce to this. -/
private theorem norm_tower_step (A : ACSpec TSig) {d : SpineDecl TSig}
    (hd : A.declFor d.head = some d) (hno : d.baseInBag = false) (X P Q : GTerm TSig) :
    acNorm A (.func d.head [.func d.head [X, P], Q])
      = Spine.rebuild d.head (Spine.spineOf d.head (acNorm A X)).1
          (sortedInsert (acNorm A Q)
            (sortedInsert (acNorm A P) (Spine.spineOf d.head (acNorm A X)).2)) := by
  rw [acNorm_app A hd hno (.func d.head [X, P]) Q, acNorm_app A hd hno X P,
    Spine.spineOf_rebuild d.head (Spine.spineOf_fst_not_expApp d.head (acNorm A X))]

/-- `acTop`'s AC branch depends on its two arguments only through the sorted union of
their bags — so equal unions give equal values. -/
theorem acTop_ac_congr (A : ACSpec TSig) {f : TSig.FunSym} {d : SpineDecl TSig}
    (hd : A.declFor f = some d) (hac : d.baseInBag = true) {b e b' e' : GTerm TSig}
    (h : insertAll (bag f b ++ bag f e) [] = insertAll (bag f b' ++ bag f e') []) :
    acTop A f [b, e] = acTop A f [b', e'] := by
  obtain ⟨c, x, cs, hins, htop⟩ := acTop_ac A hd hac b e
  obtain ⟨c', x', cs', hins', htop'⟩ := acTop_ac A hd hac b' e'
  rw [h, hins'] at hins
  obtain ⟨hhd, htl⟩ := List.cons_eq_cons.mp hins
  rw [htop, htop', hhd, htl]

/-- `insertAll … []` only permutes. -/
private theorem perm_insertAll_nil (l : List (GTerm TSig)) : (insertAll l []).Perm l := by
  simpa using insertAll_perm l []

/-- The permutation that makes the tower equation hold modulo AC: rebracketing moves one
bag past another. -/
private theorem insertAll_tower_perm (X P Q : List (GTerm TSig)) :
    insertAll (insertAll (X ++ P) [] ++ Q) [] = insertAll (insertAll (X ++ Q) [] ++ P) [] := by
  refine insertAll_canon ?_
  refine ((perm_insertAll_nil (X ++ P)).append_right Q).trans ?_
  refine List.Perm.trans ?_ ((perm_insertAll_nil (X ++ Q)).symm.append_right P)
  simp only [List.append_assoc]
  exact (List.perm_append_comm).append_left X

/-- **`NormalizerCert.equations_agree`**: both sides of every equation normalize alike.

For a tower declaration `spineOf` undoes `rebuild` and the two insertions commute; for a
genuine AC declaration both sides' bags are permutations of the same union of bags, and
`insertAll` is a function of the multiset (`insertAll_canon`). -/
theorem acTop_equations_agree (A : ACSpec TSig) :
    ∀ lhs rhs, (lhs, rhs) ∈ A.equations →
      ∀ tv, acNorm A (lhs.eval tv) = acNorm A (rhs.eval tv) := by
  intro lhs rhs hmem tv
  rw [ACSpec.equations, List.mem_flatMap] at hmem
  obtain ⟨d, hdmem, hmem⟩ := hmem
  have hd := declFor_of_mem A hdmem
  cases hac : d.baseInBag with
  | false =>
      rw [SpineDecl.equations, hac] at hmem
      simp only [Bool.false_eq_true, ite_false, List.append_nil, Spine.towerEq,
        List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
        List.map_nil]
      rw [norm_tower_step A hd hac (tv ⟨0⟩) (tv ⟨1⟩) (tv ⟨2⟩),
        norm_tower_step A hd hac (tv ⟨0⟩) (tv ⟨2⟩) (tv ⟨1⟩), sortedInsert_comm]
  | true =>
      rw [SpineDecl.equations, hac] at hmem
      rcases List.mem_append.mp hmem with h | h
      · -- the tower equation, at an AC head: rebracketing
        simp only [Spine.towerEq, List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
          List.map_nil, acNorm_func]
        refine acTop_ac_congr A hd hac ?_
        rw [bag_acTop_ac A hd hac (canon_acNorm A _) (canon_acNorm A _),
          bag_acTop_ac A hd hac (canon_acNorm A _) (canon_acNorm A _)]
        exact insertAll_tower_perm _ _ _
      · -- commutativity: the two bags are appended the other way round
        simp only [ite_true, List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
          List.map_nil, acNorm_func]
        exact acTop_ac_congr A hd hac (insertAll_canon List.perm_append_comm)

/-- **`NormalizerCert.stays_equal`**: at a declared head `acTop` rearranges a comb, and every
rearrangement is derivable from that declaration's equations — the tower equation alone
for a tower (`Spine.towerTop_stays_equal`), tower *and* commutativity for a genuine AC
symbol (§B′'s `eq_flatten_right` and `eq_comb_perm`).  Everywhere else `acTop` is
`GTerm.func`. -/
theorem acTop_implies_eq_ac (A : ACSpec TSig) {f : TSig.FunSym} {d : SpineDecl TSig}
    (hd : A.declFor f = some d) (hac : d.baseInBag = true) (b e : GTerm TSig) :
    EquationalEq A.equations (.func f [b, e]) (acTop A f [b, e]) := by
  have hdm : d ∈ A.decls := declFor_mem A hd
  have hhead : d.head = f := declFor_head A hd
  subst hhead
  obtain ⟨c, x, cs, hins, htop⟩ := acTop_ac A hd hac b e
  rw [htop]
  have hcomb : comb d.head (bag d.head b ++ bag d.head e)
      = Spine.rebuild d.head b
          ((Spine.spineOf d.head e).1 :: (Spine.spineOf d.head e).2) := by
    show Spine.rebuild d.head (Spine.spineOf d.head b).1
        ((Spine.spineOf d.head b).2 ++
          (Spine.spineOf d.head e).1 :: (Spine.spineOf d.head e).2) = _
    rw [← rebuild_append, Spine.rebuild_spineOf]
  have h1 : EquationalEq A.equations (.func d.head [b, e])
      (comb d.head (bag d.head b ++ bag d.head e)) := by
    have h := eq_flatten_right A hdm hac b (Spine.spineOf d.head e).1
      (Spine.spineOf d.head e).2
    rw [Spine.rebuild_spineOf] at h
    rw [hcomb]
    exact h
  have h2 := eq_comb_perm A hdm hac (perm_insertAll_nil
    (bag d.head b ++ bag d.head e)).symm
  rw [hins] at h2
  exact h1.trans h2

theorem acTop_stays_equal (A : ACSpec TSig) :
    ∀ f args, EquationalEq A.equations (.func f args) (acTop A f args) := by
  intro f args
  cases hdf : A.declFor f with
  | none => rw [acTop_none A f args hdf]; exact .refl _
  | some d =>
      by_cases hlen : args.length = 2
      · match args, hlen with
        | [b, e], _ =>
            cases hac : d.baseInBag with
            | false =>
                rw [acTop_dh A hdf hac]
                refine EquationalEq.mono ?_ (Spine.towerTop_stays_equal f f [b, e])
                rw [← declFor_head A hdf]
                exact towerEq_subset A (declFor_mem A hdf)
            | true => exact acTop_implies_eq_ac A hdf hac b e
      · rw [acTop_len A f args hlen]; exact .refl _

/-- **`NormalizerCert.output_normal`**: applied to normalized arguments, `acTop A` returns a term
already in normal form — because the result is `Canon A`. -/
theorem acTop_output_normal (A : ACSpec TSig) :
    ∀ f args, (∀ a ∈ args, IsNormalized (acTop A) a) →
      IsNormalized (acTop A) (acTop A f args) := by
  intro f args h
  exact canon_norm_eq A _
    (canon_acTop A f args (fun a ha => canon_of_isNormalized A (h a ha)))

/-! ## §E  The obligation, discharged -/

/-- **`acTop A` is a good normalizing constructor for `A.equations`** — for every spine
specification, towers and genuine AC symbols alike.  All three conditions of
`Normalization.NormalizerCert`. -/
theorem acTop_cert (A : ACSpec TSig) : NormalizerCert A.equations (acTop A) where
  equations_agree := acTop_equations_agree A
  stays_equal := acTop_stays_equal A
  output_normal := acTop_output_normal A

/-- **The payoff.**  `acNorm A` decides equality modulo `A.equations`. -/
theorem acNorm_isNormalizingFor (A : ACSpec TSig) :
    IsNormalizingFor A.equations (acNorm A) :=
  isNormalizingFor (acTop_cert A)

/-- …so the theory is decidable: normalize and compare. -/
def decACEq (A : ACSpec TSig) (s t : GTerm TSig) :
    Decidable (EquationalEq A.equations s t) :=
  decEquationalEq (acNorm_isNormalizingFor A) s t

/-- …and `acNorm A` really does produce normal forms. -/
theorem acNorm_idempotent (A : ACSpec TSig) (t : GTerm TSig) :
    acNorm A (acNorm A t) = acNorm A t :=
  norm_idempotent (acTop_cert A).toSoundNormalizer t

/-! ### The tower-only corollaries

The `NoAC` versions the DH instance is built from, kept so that nothing downstream has
to change: they are the general theorems with the hypothesis ignored. -/

theorem acTop_eq_implies_of_noAC (A : ACSpec TSig) (_hA : A.NoAC) :
    ∀ lhs rhs, (lhs, rhs) ∈ A.equations →
      ∀ tv, acNorm A (lhs.eval tv) = acNorm A (rhs.eval tv) :=
  acTop_equations_agree A

theorem acTop_implies_eq_of_noAC (A : ACSpec TSig) (_hA : A.NoAC) :
    ∀ f args, EquationalEq A.equations (.func f args) (acTop A f args) :=
  acTop_stays_equal A

theorem acTop_normalizes_of_noAC (A : ACSpec TSig) (_hA : A.NoAC) :
    ∀ f args, (∀ a ∈ args, IsNormalized (acTop A) a) →
      IsNormalized (acTop A) (acTop A f args) :=
  acTop_output_normal A

theorem acTop_cert_of_noAC (A : ACSpec TSig) (_hA : A.NoAC) : NormalizerCert A.equations (acTop A) :=
  acTop_cert A

theorem acNorm_isNormalizingFor_of_noAC (A : ACSpec TSig) (_hA : A.NoAC) :
    IsNormalizingFor A.equations (acNorm A) :=
  acNorm_isNormalizingFor A

theorem acNorm_idempotent_of_noAC (A : ACSpec TSig) (_hA : A.NoAC) (t : GTerm TSig) :
    acNorm A (acNorm A t) = acNorm A t :=
  acNorm_idempotent A t

end TamaleanCore.AC
