import TamaleanEngine.Theory.Spine
import TamaleanEngine.Theory.NormalizationSpec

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

end TamaleanCore.AC

namespace TamaleanCore.AC

open TamaleanCore TamaleanCore.TermOrder TamaleanCore.Sorted TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-! ## §B′  What one genuine AC declaration proves

A declaration with `baseInBag = true` contributes *both* of its symbol's equations: the
tower equation `f(f(x,y),z) = f(f(x,z),y)` (already `Spine.towerEq`) and commutativity
`f(x,y) = f(y,x)`.  Between them they generate associativity — `eq_assoc` — and hence
"the value of a left comb depends only on the multiset of its elements"
(`eq_comb_perm`), which is exactly the identification `acTop`'s AC branch performs.

Nothing in this section mentions normalization; it is pure equational reasoning at one
declared head, and it is what `NormalizerCert.stays_equal` is discharged with. -/

/-- The left comb over a list, with a junk value at `[]` (`acTop`'s AC branch never
produces an empty bag — `insertAll_bag_length`).  It is only a device for stating
`eq_comb_perm` by induction on a permutation. -/
def comb (f : TSig.FunSym) : List (GTerm TSig) → GTerm TSig
  | [] => .func f []
  | c :: cs => Spine.rebuild f c cs

end TamaleanCore.AC
