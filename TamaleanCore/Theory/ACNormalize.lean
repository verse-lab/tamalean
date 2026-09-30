import TamaleanCore.Theory.SpineSpec

/-!
# The spine engine's data layer: many symbols, one normalizer

A tower normalizer (the DH instance, say) needs *one* binary symbol whose left-nested occurrences are
flattened, sorted and rebuilt.  Nothing in that construction is about
Diffie–Hellman, and nothing in it is about there being only one such symbol.  This
module makes the declaration data:

* a **`SpineDecl`** names one function symbol and says whether the spine's *base*
  rejoins the argument bag — `false` is an exponent tower `exp(exp(b,x),y)` (base `b`,
  bag `{x,y}`), `true` is a genuine AC symbol `f(f(a,b),c)` (bag `{a,b,c}`);
* an **`ACSpec`** is a list of them, at most one per symbol (`decls_nodup`);
* **`acTop`** is the resulting normalizing constructor and `acNorm = norm (acTop A)`
  the normalizer, structural throughout so the kernel can evaluate it under `decide`;
* **`ACSpec.equations`** is the theory it is meant to decide — for each declaration
  the tower equation `Spine.towerEq`, plus commutativity when the base is in the bag.

The `baseInBag := false` branch *literally calls* `Spine.canonTop`.  That is the point:
a one-tower-symbol theory (for example the DH instance of the theory library) is the
instance `towerSpec₁ exp` (`ACNormalizeSpec.lean` carries the bridge and the
`NormalizerCert` proof), so there is exactly one spine normalizer in the repo rather than
parallel developments.

Two deliberate omissions from the prototype this is lifted from
(`scratchpad/Layered.lean`):

* `SpineDecl` carries **no** `funArity head = 2` field.  `acTop` matches the argument
  list against `[b, e]` literally, so a declaration for a non-binary head is simply
  inert and every law below holds regardless; arity is a *frontend* check.  Dropping
  the field is what lets a tower theory (DH's carrier, `Sig` and `exp`) keep its signature — a protocol
  supplies a symbol, not a symbol plus an arity proof.
* the flattening in the `baseInBag := true` branch is written with `bag` on *both*
  arguments (`f(a, f(b,c))` is as much a spine as `f(f(a,b),c)`), so the AC branch is
  already the real thing; only its `NormalizerCert` proof is deferred.

Structural recursion only, and the recursion position is a literal: a computed
recursion argument is rejected by the structural-recursion checker, and well-founded
recursion does not reduce in the kernel.
-/

namespace TamaleanCore.AC

open TamaleanCore TamaleanCore.Sorted TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-! ## Declarations -/

/-- One **spine declaration**: a function symbol whose left-nested occurrences are
flattened into an ordered bag, and a flag saying whether the spine's base is itself a
bag element (`true` for a genuine AC symbol, `false` for an exponent tower).

There is deliberately no arity field: `acTop` matches `[b, e]` literally, so a
declaration for a head of any other arity is inert. -/
structure SpineDecl (TSig : GTermSignature) where
  /-- the declared symbol -/
  head : TSig.FunSym
  /-- is the spine's base itself a bag element? (`true` = AC, `false` = tower) -/
  baseInBag : Bool

/-- A **spine theory**: finitely many declarations, at most one per symbol. -/
structure ACSpec (TSig : GTermSignature) where
  /-- the declarations -/
  decls : List (SpineDecl TSig)
  /-- at most one declaration per symbol -/
  decls_nodup : decls.Pairwise (fun a b => a.head ≠ b.head)

/-- The declaration governing `f`, if any. -/
def ACSpec.declFor (A : ACSpec TSig) (f : TSig.FunSym) : Option (SpineDecl TSig) :=
  A.decls.find? (fun d => d.head = f)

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

/-- The whole argument bag of `t` at `f`: the spine's base followed by its list.  For
a `baseInBag` symbol this is the multiset `f` is associative-commutative over. -/
def bag (f : TSig.FunSym) (t : GTerm TSig) : List (GTerm TSig) :=
  (Spine.spineOf f t).1 :: (Spine.spineOf f t).2

/-- **The normalizing constructor.**  Applied to already-normalized arguments:

* undeclared head, or any arity but two — `GTerm.func`, untouched;
* `baseInBag := false` — literally `Spine.canonTop`: flatten the base's spine and
  insert the second argument in sorted position;
* `baseInBag := true` — flatten *both* arguments into one bag, insertion-sort it, and
  let the `le`-least element be the canonical base.

The empty-bag branch is unreachable (`bag` is never empty, so the sorted bag has at
least two elements — `insertAll_bag_length`); it is written out rather than eliminated
because eliminating it would need a proof inside a definition the kernel must reduce. -/
def acTop (A : ACSpec TSig) : NormConstructor TSig := fun f args =>
  match A.declFor f, args with
  | some d, [b, e] =>
      if d.baseInBag then
        match insertAll (bag f b ++ bag f e) [] with
        | [] => .func f args
        | c :: cs => Spine.rebuild f c cs
      else Spine.canonTop f (.func f args)
  | _, _ => .func f args

/-- **The normalizer**: `acTop` applied bottom-up.  Structural, hence reducible in the
kernel, which is what `decide`-checked plans need. -/
def acNorm (A : ACSpec TSig) : GTerm TSig → GTerm TSig := norm (acTop A)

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

/-- The equations one declaration denotes: the tower equation of `Spine`
(`f(f(x,y),z) = f(f(x,z),y)` — reorder the bag) and, when the base joins the bag,
commutativity.  Together those two generate associativity and commutativity. -/
def SpineDecl.equations (d : SpineDecl TSig) : Equations TSig :=
  Spine.towerEq d.head ++
    (if d.baseInBag then
        [((.func d.head [.metaVar ⟨0⟩, .metaVar ⟨1⟩] : GTermPattern TSig),
          (.func d.head [.metaVar ⟨1⟩, .metaVar ⟨0⟩] : GTermPattern TSig))]
      else [])

/-- The theory a spine specification denotes. -/
def ACSpec.equations (A : ACSpec TSig) : Equations TSig :=
  A.decls.flatMap SpineDecl.equations

/-- The tower equation of a declaration is one of its spec's equations. -/
theorem towerEq_subset (A : ACSpec TSig) {d : SpineDecl TSig} (hd : d ∈ A.decls) :
    Spine.towerEq d.head ⊆ A.equations := by
  intro x hx
  rw [ACSpec.equations, List.mem_flatMap]
  exact ⟨d, hd, by rw [SpineDecl.equations]; exact List.mem_append_left _ hx⟩

/-! ## The three specifications that matter -/

/-- No declarations: the free algebra. -/
def ACSpec.empty (TSig : GTermSignature) : ACSpec TSig where
  decls := []
  decls_nodup := List.Pairwise.nil

/-- **One tower symbol, as a spine specification**: one symbol, base *not* in the bag —
the tower analogue of `acSpec₁`.  (The DH exponent-commutativity fragment of the
theory library is this spec at `exp`.) -/
def towerSpec₁ (exp : TSig.FunSym) : ACSpec TSig where
  decls := [⟨exp, false⟩]
  decls_nodup := by simp

/-- One genuine AC symbol: base in the bag. -/
def acSpec₁ (f : TSig.FunSym) : ACSpec TSig where
  decls := [⟨f, true⟩]
  decls_nodup := by simp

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
