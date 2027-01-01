module

public import Tamalean.Engine.Theory.ExpRingNormalize
public import Tamalean.Engine.Theory.ACNormalize
public import Tamalean.Engine.Theory.Groups

/-!
# A normalizer described per symbol

A theory's normalizer, given symbol by symbol (`SymbolNormalizer`): a map from each symbol of the
theory to how normalization treats it, read by `SymbolNormalizer.lookup`, whose entries may come in
any order.  Each symbol of the theory is

* **kept** (`SymbolNorm.kept`): normalization leaves its applications as they are;
* **associative and commutative with a unit** (`SymbolNorm.ac`): the atoms of both arguments,
  sorted, as the DH monoid's `mulN`; with a **merge**, each atom is first merged into an atom with
  its key, into one atom or none (`Merge.sum`).  The merges: `f(g(…x…), g(…y…)) ⇒ g(…h(x, y)…)`,
  `g` linear in one argument (`MergeForm.linear`), `f(x, x) ⇒ u` (`MergeForm.cancel`), and a rule
  `left, right ⇒ result` (`MergeRule`), for which the theory proves the laws: two atoms that match
  `left` and `right` with one value for the variables the two share (their key) become `result`,
  normalized, and cancel when that is the unit;
* **associative and commutative only** (`SymbolNorm.acOnly`): no unit and no merge, the atoms of
  both arguments, sorted, as AC normalization (`AC.acTop`);
* **an abelian group's product** (`SymbolNorm.group`), with its **inverse**
  (`SymbolNorm.inverse`): Lankford normal forms, as Tamarin's Diffie–Hellman exponents
  (`DHGroup.gmul`, `DHGroup.ginv`); with a **merge**, the atoms with a key are kept positive, an
  inverse one negated (`MergeForm.neg`), and merged as at an AC symbol (`Merge.gmul`);
* **a commutative ring's product** (`SymbolNorm.ring`), over an abelian group's entry: integer
  polynomials, every monomial of one factor times every monomial of the other, as the exponent
  ring of `diffie-hellman-additive` (`ExpRing.rmul`);
* **with rules at the root** (`SymbolNorm.root`): oriented equations, the first whose left side
  matches the application on its normal arguments rewrites it (`RootForm.rules`);
* **an action of exponents** (`RootForm.action`), at a binary root: `f(x, one) ⇒ x` and
  `f(f(x, y), z) ⇒ f(x, y·z)`, the product a group's or a ring's entry (`Exponents`), with an
  absorbing base `n`, `f(n, x) ⇒ n`, and at a ring's zero `f(x, zero) ⇒ n`; optionally distributing
  over an AC symbol with the unit `n` (`actionTop`), as Diffie–Hellman's exponentiation.

Where patterns cannot say it, a merge or a rule at the root is a function (`MergeForm.fn`,
`RootForm.fn`); such an entry gives its symbol no search moves, so the frontend rejects a model over
a table with one (`SymbolNormalizer.withoutMoves`).  Matching is syntactic (`matchPat`).  An entry
stands for equations besides AC (`SymbolNorm.equations`; the table's,
`SymbolNormalizer.equations`).  `SymbolNormalizer.ofEquations` reads a table off a theory's
equations, each oriented left to right, and lists those of no recognized shape: a symbol is AC with
its unit and merge, has rules at the root, or is kept.

`SymbolNormalizer.top` is the normalizing constructor.  The proofs that it is certified and has the
laws `NormalizedEquationalTheory` asks are in `Tamalean/Metatheory/Theories/SymbolNormalizer/`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

open Tamalean.Engine.Sorted Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)
open GTermPattern (x y z)

variable {TSig : GTermSignature}

/-! ## Matching -/

/-- Values of pattern variables. -/
abbrev Binding (TSig : GTermSignature) := List (TermMetaId × GTerm TSig)

/-- The valuation of a binding (an unbound variable is the constant `""`). -/
def Binding.val (b : Binding TSig) : TermValuation TSig := fun x => (b.lookup x).getD (.const "")

mutual

/-- **Syntactic matching**: `b` extended so that `p` at its values is `t`, if there is one. -/
def matchPat : GTermPattern TSig → GTerm TSig → Binding TSig → Option (Binding TSig)
  | .metaVar x, t, b =>
      match b.lookup x with
      | some s => if s = t then some b else none
      | none => some ((x, t) :: b)
  | .fresh n, t, b => if t = .fresh n then some b else none
  | .const s, t, b => if t = .const s then some b else none
  | .func f ps, .func g ts, b => if f = g then matchPats ps ts b else none
  | .func _ _, _, _ => none

/-- `matchPat`, argument by argument. -/
def matchPats : List (GTermPattern TSig) → List (GTerm TSig) → Binding TSig →
    Option (Binding TSig)
  | [], [], b => some b
  | p :: ps, t :: ts, b =>
      match matchPat p t b with
      | some b' => matchPats ps ts b'
      | none => none
  | _, _, _ => none

end

mutual

/-- `p` at the values of `b`, normalized at `p`'s own nodes by `top`. -/
def evalWith (top : NormConstructor TSig) (b : Binding TSig) : GTermPattern TSig → GTerm TSig
  | .metaVar x => b.val x
  | .fresh n => .fresh n
  | .const s => .const s
  | .func f ps => top f (evalWithList top b ps)

/-- `evalWith`, argument by argument. -/
def evalWithList (top : NormConstructor TSig) (b : Binding TSig) :
    List (GTermPattern TSig) → List (GTerm TSig)
  | [] => []
  | p :: ps => evalWith top b p :: evalWithList top b ps

end

/-! ## Merges -/

/-- **A merge of two atoms of an AC symbol**: two atoms with one key become one atom, or none. -/
structure Merge (TSig : GTermSignature) where
  /-- the key of an atom that merges, `none` for one that does not -/
  key : GTerm TSig → Option (List (GTerm TSig))
  /-- two atoms with one key, merged: one atom, or `none` when they cancel -/
  combine : GTerm TSig → GTerm TSig → Option (GTerm TSig)

namespace Merge

variable (M : Merge TSig)

/-- `g` and `f` have one key. -/
def mergeable (g f : GTerm TSig) : Bool :=
  match M.key g with
  | some k => decide (M.key f = some k)
  | none => false

/-- **Insert an atom** into a list of atoms: merged into the first atom with its key, appended
when there is none. -/
def ins (f : GTerm TSig) : List (GTerm TSig) → List (GTerm TSig)
  | [] => [f]
  | g :: gs =>
      if M.mergeable g f then
        match M.combine g f with
        | some h => h :: gs
        | none => gs
      else g :: ins f gs

/-- **The sum** at the AC symbol `op` with unit `u`: the atoms of both summands inserted one by
one, sorted and written back. -/
def sum (op u : TSig.FunSym) (a b : GTerm TSig) : GTerm TSig :=
  encode op u (insertAll ((xflat op u a ++ xflat op u b).foldr M.ins []) [])

end Merge

/-- **A merge as a rule** `left, right ⇒ result`. -/
structure MergeRule (TSig : GTermSignature) where
  /-- the first atom -/
  left : GTermPattern TSig
  /-- the second atom -/
  right : GTermPattern TSig
  /-- what the two become -/
  result : GTermPattern TSig

namespace MergeRule

variable (R : MergeRule TSig)

/-- The variables both atoms have. -/
def shared : List TermMetaId := R.left.metas.filter fun x => decide (x ∈ R.right.metas)

/-- The key of an atom that matches `left`: the values of the shared variables. -/
def key (t : GTerm TSig) : Option (List (GTerm TSig)) :=
  (matchPat R.left t []).map fun b => R.shared.map b.val

/-- `g` and `f` merged: `result` at the values that match them to `left` and `right`, normalized
by `base`; none when that is the unit `u`. -/
def combine (base : NormConstructor TSig) (u : TSig.FunSym) (g f : GTerm TSig) :
    Option (GTerm TSig) :=
  match matchPat R.left g [] with
  | none => none
  | some b =>
      match matchPat R.right f b with
      | none => none
      | some b' =>
          let r := evalWith base b' R.result
          if r = .func u [] then none else some r

/-- The merge, with results normalized by `base` and the unit `u`. -/
def toMerge (base : NormConstructor TSig) (u : TSig.FunSym) : Merge TSig :=
  ⟨R.key, R.combine base u⟩

end MergeRule

/-- A list without its `i`-th element, and that element. -/
def argSplit {α : Type} : Nat → List α → Option (List α × α)
  | _, [] => none
  | 0, a :: as => some (as, a)
  | i + 1, a :: as => (argSplit i as).map fun p => (a :: p.1, p.2)

/-- `v` put at position `i` of a list (at its end past it). -/
def argPut {α : Type} : Nat → α → List α → List α
  | 0, v, as => v :: as
  | _ + 1, v, [] => [v]
  | i + 1, v, a :: as => a :: argPut i v as

/-- The arguments of a `g`-application of arity `n` without the `i`-th, and that one. -/
def gSplit (g : TSig.FunSym) (n i : Nat) : GTerm TSig → Option (List (GTerm TSig) × GTerm TSig)
  | .func g' args => if g' = g ∧ args.length = n then argSplit i args else none
  | _ => none

/-- The key and the value of an atom for a merge linear in the `i`-th of the `n` arguments of `g`:
its other arguments and its `i`-th (`gSplit`).  With `one` and `n = 2`, an atom `t` of another
shape has the key `[t]` and the value `one`: it stands for `g` at `t` and `one`. -/
def linSplit (g : TSig.FunSym) (n i : Nat) (one : Option TSig.FunSym) (t : GTerm TSig) :
    Option (List (GTerm TSig) × GTerm TSig) :=
  match gSplit g n i t with
  | some p => some p
  | none => if n = 2 then one.map fun o => ([t], .func o []) else none

/-- `g` at the key `k` and the value `s`, normalized by `base`; none when that is `u`. -/
def linBuild (base : NormConstructor TSig) (u g : TSig.FunSym) (i : Nat) (k : List (GTerm TSig))
    (s : GTerm TSig) : Option (GTerm TSig) :=
  let r := base g (argPut i s k)
  if r = .func u [] then none else some r

/-- **A linear merge** at the AC symbol with unit `u`: `f(g(…x…), g(…y…)) ⇒ g(…h(x, y)…)`.  Two
atoms with one key (`linSplit`) become `g` at the key and the sum by `h` of their values,
normalized by `base`: `g`'s entry decides what that is, and none when it is `u` (`linBuild`). -/
def Merge.linear (base : NormConstructor TSig) (u g : TSig.FunSym) (n i : Nat) (h : TSig.FunSym)
    (one : Option TSig.FunSym) : Merge TSig where
  key t := (linSplit g n i one t).map (·.1)
  combine a b :=
    match linSplit g n i one a, linSplit g n i one b with
    | some (k, va), some (_, vb) => linBuild base u g i k (base h [va, vb])
    | _, _ => none

/-- **Cancelling equal atoms**: `f(x, x) ⇒ u`, every atom its own key, two of one key none. -/
def Merge.cancel : Merge TSig := ⟨fun t => some [t], fun _ _ => none⟩

/-- **How two atoms of an AC symbol merge.** -/
inductive MergeForm (TSig : GTermSignature) where
  /-- `f(g(…x…), g(…y…)) ⇒ g(…h(x, y)…)`: `g` (`into`) of `arity` arguments linear in the one at
  `pos`, the values summed by `h` (`sum`), with `g(t, one) = t` when `one` is given
  (`Merge.linear`) -/
  | linear (into : TSig.FunSym) (arity pos : Nat) (sum : TSig.FunSym) (one : Option TSig.FunSym)
  /-- `f(x, x) ⇒ u` (`Merge.cancel`) -/
  | cancel
  /-- by a rule, with a proof of its own -/
  | rule (R : MergeRule TSig)
  /-- by functions, where a rule cannot say it -/
  | fn (M : Merge TSig)

/-- The merge, with results normalized by `base` and the unit `u`. -/
def MergeForm.toMerge (base : NormConstructor TSig) (u : TSig.FunSym) : MergeForm TSig → Merge TSig
  | .linear g n i h one => Merge.linear base u g n i h one
  | .cancel => Merge.cancel
  | .rule R => R.toMerge base u
  | .fn M => M

/-- **The negation of an atom with a key**, at a group with unit `u`: for a linear merge, `g` at
the key and the value's inverse by `inv?`, the inverse of `h`'s group, normalized by `base` (none
when that is `u`); for a cancelling merge, the atom itself. -/
def MergeForm.neg (inv? : TSig.FunSym → Option TSig.FunSym) (base : NormConstructor TSig)
    (u : TSig.FunSym) : MergeForm TSig → GTerm TSig → Option (GTerm TSig)
  | .linear g n i h one, t =>
      match linSplit g n i one t, inv? h with
      | some (k, v), some hi => linBuild base u g i k (base hi [v])
      | _, _ => none
  | .cancel, t => some t
  | .rule _, _ | .fn _, _ => none

open Theories.DHGroup (SBag gadd gflat gNF) in
/-- A signed bag with the atoms with a key positive and merged: those of the denominator negated
by `neg` into the numerator (dropped at none), then the numerator's merged (`Merge.ins`). -/
def Merge.gpre (M : Merge TSig) (neg : GTerm TSig → Option (GTerm TSig)) (X : SBag TSig) :
    SBag TSig :=
  ((X.1 ++ (X.2.filter fun v => (M.key v).isSome).filterMap neg).foldr M.ins [],
    X.2.filter fun v => (M.key v).isNone)

open Theories.DHGroup (SBag gadd gflat gNF) in
/-- **An abelian group's product with a merge**: the Lankford normal form of the two signed bags
(`DHGroup.gmul`), the atoms with a key positive and merged (`Merge.gpre`). -/
def Merge.gmul (M : Merge TSig) (neg : GTerm TSig → Option (GTerm TSig))
    (mult inv one : TSig.FunSym) (a b : GTerm TSig) : GTerm TSig :=
  gNF mult inv one (M.gpre neg (gadd (gflat mult inv one a) (gflat mult inv one b)))

open Theories.DHGroup (SBag gadd gflat gNF) in
/-- **Its inverse**: the swapped signed bag, the atoms with a key positive and merged. -/
def Merge.ginv (M : Merge TSig) (neg : GTerm TSig → Option (GTerm TSig))
    (mult inv one : TSig.FunSym) (a : GTerm TSig) : GTerm TSig :=
  gNF mult inv one (M.gpre neg (gflat mult inv one a).swap)

/-- The variable of a linear equation's `j`-th key argument: the variables are numbered in the
order of `g`'s arguments, the two values at `i` taking `⟨i⟩` and `⟨i + 1⟩`. -/
def linKey (i j : Nat) : TermMetaId := if j < i then ⟨j⟩ else ⟨j + 2⟩

/-- The arguments of a linear equation's `g`: `v` at `i`, the key's variables elsewhere. -/
def linPats (n i : Nat) (v : GTermPattern TSig) : List (GTermPattern TSig) :=
  argPut i v ((List.range (n - 1)).map fun j => .metaVar (linKey i j))

/-- The equation the merge at `f` with unit `u` stands for, if it has one. -/
def MergeForm.equation (f u : TSig.FunSym) : MergeForm TSig →
    Option (GTermPattern TSig × GTermPattern TSig)
  | .linear g n i h _ =>
      some (.func f [.func g (linPats n i (.metaVar ⟨i⟩)),
          .func g (linPats n i (.metaVar ⟨i + 1⟩))],
        .func g (linPats n i (.func h [.metaVar ⟨i⟩, .metaVar ⟨i + 1⟩])))
  | .cancel => some (.func f [x, x], .func u [])
  | .rule R => some (.func f [R.left, R.right], R.result)
  | .fn _ => none

/-- **The exponents of an action**: an abelian group's product, or a commutative ring's. -/
inductive Exponents (TSig : GTermSignature) where
  /-- the product `mult` of an abelian group with the inverse `inv` and the unit `one` -/
  | group (mult inv one : TSig.FunSym)
  /-- the product `mult` with the unit `one` of a commutative ring over the abelian group `add`
  with the inverse `neg` and the unit `zero` -/
  | ring (add neg zero mult one : TSig.FunSym)

namespace Exponents

/-- The product. -/
def mult : Exponents TSig → TSig.FunSym
  | .group m _ _ | .ring _ _ _ m _ => m

/-- The product's unit. -/
def one : Exponents TSig → TSig.FunSym
  | .group _ _ o | .ring _ _ _ _ o => o

/-- The product of two normal forms, as the product's entry computes it. -/
def mul : Exponents TSig → GTerm TSig → GTerm TSig → GTerm TSig
  | .group m i o, a, b => Theories.DHGroup.gmul m i o a b
  | .ring a n z m o, x, y => Theories.DHGroup.gNF a n z (Theories.ExpRing.bagMul m o
      (Theories.DHGroup.gflat a n z x) (Theories.DHGroup.gflat a n z y))

/-- Whether `e` is a ring's zero. -/
def isZero : Exponents TSig → GTerm TSig → Bool
  | .group _ _ _, _ => false
  | .ring _ _ z _ _, e => decide (e = .func z [])

end Exponents

/-- **An action of the exponents `X` at `f`**, with the absorbing base `n`, and distributing over
the AC symbol `over` with the unit `n` when given: `f(x, one) ⇒ x`, `f(n, x) ⇒ n` and
`f(f(x, y), z) ⇒ f(x, y·z)` (the DH monoid's exponent layer over `X.mul`, `DHMonoid.expTop`); at
a ring's zero, `n`; with `over`, the layer at each atom of the base at `over`, sorted. -/
def actionTop (X : Exponents TSig) (n : TSig.FunSym) (over : Option TSig.FunSym) (f : TSig.FunSym)
    (b e : GTerm TSig) : GTerm TSig :=
  if X.isZero e then .func n []
  else
    match over with
    | none => Theories.DHMonoid.expTop f X.one n X.mul b e
    | some g => encode g n (insertAll ((xflat g n b).map fun c =>
        Theories.DHMonoid.expTop f X.one n X.mul c e) [])

/-- **How a symbol with rules at the root rewrites.** -/
inductive RootForm (TSig : GTermSignature) where
  /-- by oriented equations: the first whose left side matches -/
  | rules (rs : List (GTermPattern TSig × GTermPattern TSig))
  /-- by a function, where equations cannot say it -/
  | fn (rule : List (GTerm TSig) → Option (GTerm TSig))
  /-- as an action of the exponents `X`, with the absorbing base `n` (`actionTop`) -/
  | action (X : Exponents TSig) (n : TSig.FunSym) (over : Option TSig.FunSym)

/-- The first of the rules whose left side matches `t`, at the matched values. -/
def rewriteBy (t : GTerm TSig) : List (GTermPattern TSig × GTermPattern TSig) → Option (GTerm TSig)
  | [] => none
  | (l, r) :: rs =>
      match matchPat l t [] with
      | some b => some (r.eval b.val)
      | none => rewriteBy t rs

/-- What the rules make of `f(args)`, if anything. -/
def RootForm.rewrite (f : TSig.FunSym) (args : List (GTerm TSig)) :
    RootForm TSig → Option (GTerm TSig)
  | .rules rs => rewriteBy (.func f args) rs
  | .fn rule => rule args
  | .action X n over =>
      match args with
      | [b, e] => some (actionTop X n over f b e)
      | _ => none

/-- The equations an action at `f` stands for: `f(x, one) = x`, `f(n, x) = n`,
`f(f(x, y), z) = f(x, mult(y, z))`; at a ring's zero, `f(x, zero) = n`; with `over`,
`f(over(x, y), z) = over(f(x, z), f(y, z))`. -/
def actionEquations (f : TSig.FunSym) (X : Exponents TSig) (n : TSig.FunSym)
    (over : Option TSig.FunSym) : Equations TSig :=
  [(.func f [x, .func X.one []], x), (.func f [.func n [], x], .func n []),
    (.func f [.func f [x, y], z], .func f [x, .func X.mult [y, z]])] ++
  (match X with
    | .ring _ _ zero _ _ => [(.func f [x, .func zero []], .func n [])]
    | .group _ _ _ => []) ++
  (match over with
    | some g => [(.func f [.func g [x, y], z], .func g [.func f [x, z], .func f [y, z]])]
    | none => [])

/-- The equations the rules at the root of `f` stand for. -/
def RootForm.equations (f : TSig.FunSym) : RootForm TSig → Equations TSig
  | .rules rs => rs
  | .fn _ => []
  | .action X n over => actionEquations f X n over

/-- **How normalization treats a symbol of the theory.** -/
inductive SymbolNorm (TSig : GTermSignature) where
  /-- left as it is -/
  | kept
  /-- associative and commutative with the unit `unit`, with an optional merge -/
  | ac (unit : TSig.FunSym) (merge : Option (MergeForm TSig))
  /-- associative and commutative, with no unit and no merge -/
  | acOnly
  /-- an abelian group's product, with its inverse `inv` and unit `unit`, and an optional merge -/
  | group (inv unit : TSig.FunSym) (merge : Option (MergeForm TSig))
  /-- the inverse of the abelian group whose product is `mult` -/
  | inverse (mult unit : TSig.FunSym)
  /-- a commutative ring's product with the unit `one`, distributing over the abelian group `add`
  with the inverse `neg` and the unit `zero` -/
  | ring (add neg zero one : TSig.FunSym)
  /-- rewritten at the root by `rule` on the normal arguments, when it applies -/
  | root (rule : RootForm TSig)

namespace SymbolNorm

/-- The inverse of a group's product, by the entries `look`. -/
def invOf (look : TSig.FunSym → Option (SymbolNorm TSig)) (h : TSig.FunSym) : Option TSig.FunSym :=
  match look h with
  | some (.group i _ _) => some i
  | _ => none

/-- The normal form of `f(args)`, for normal `args`, at a symbol treated as `k`, with the entries
`look`, a merge's result normalized by `base`. -/
def apply (look : TSig.FunSym → Option (SymbolNorm TSig)) (base : NormConstructor TSig) :
    SymbolNorm TSig → TSig.FunSym → List (GTerm TSig) → GTerm TSig
  | .kept, f, args => .func f args
  | .ac u none, f, [a, b] => mulN f u a b
  | .ac u (some m), f, [a, b] => (m.toMerge base u).sum f u a b
  | .ac _ _, f, args => .func f args
  | .acOnly, f, args => AC.acTop (AC.acSpec₁ f) f args
  | .group i u none, f, [a, b] => Theories.DHGroup.gmul f i u a b
  | .group i u (some m), f, [a, b] => (m.toMerge base u).gmul (m.neg (invOf look) base u) f i u a b
  | .group _ _ _, f, args => .func f args
  | .inverse m u, f, [a] =>
      match look m with
      | some (.group _ _ (some mf)) => (mf.toMerge base u).ginv (mf.neg (invOf look) base u) m f u a
      | _ => Theories.DHGroup.ginv m f u a
  | .inverse _ _, f, args => .func f args
  | .ring a n z o, f, [x, y] =>
      Theories.DHGroup.gNF a n z (Theories.ExpRing.bagMul f o
        (Theories.DHGroup.gflat a n z x) (Theories.DHGroup.gflat a n z y))
  | .ring _ _ _ _, f, args => .func f args
  | .root r, f, args => (r.rewrite f args).getD (.func f args)

/-- Without its merge. -/
def withoutMerge : SymbolNorm TSig → SymbolNorm TSig
  | .ac u _ => .ac u none
  | .group i u _ => .group i u none
  | k => k

/-- Whether normalization keeps the head and the arity of its applications. -/
def keepsShape : SymbolNorm TSig → Bool
  | .kept | .acOnly => true
  | _ => false

/-- Whether the symbol is associative and commutative. -/
def isAC : SymbolNorm TSig → Bool
  | .ac _ _ | .acOnly | .group _ _ _ | .ring _ _ _ _ => true
  | _ => false

/-- The unit, for an AC symbol. -/
def acUnit? : SymbolNorm TSig → Option TSig.FunSym
  | .ac u _ => some u
  | _ => none

/-- The unit law `f(x, u) = x`. -/
def unitEquation (f u : TSig.FunSym) : GTermPattern TSig × GTermPattern TSig :=
  (.func f [x, .func u []], x)

/-- An abelian group's axioms besides AC, for the product `f`, the inverse `i` and the unit `u`:
`f(x, u) = x` and `f(x, i(x)) = u`. -/
def groupEquations (f i u : TSig.FunSym) : Equations TSig :=
  [unitEquation f u, (.func f [x, .func i [x]], .func u [])]

/-- A commutative ring's equations for its product `f` with the unit `o` besides AC and its sum's:
`f(x, o) = x` and `f(x, a(y, z)) = a(f(x, y), f(x, z))`. -/
def ringEquations (f a o : TSig.FunSym) : Equations TSig :=
  [unitEquation f o, (.func f [x, .func a [y, z]], .func a [.func f [x, y], .func f [x, z]])]

/-- The equations besides AC that the symbol `f`'s entry stands for. -/
def equations (f : TSig.FunSym) : SymbolNorm TSig → Equations TSig
  | .kept => []
  | .ac u m => unitEquation f u :: ((m.bind (·.equation f u)).toList)
  | .acOnly => []
  | .group i u m => groupEquations f i u ++ (m.bind (·.equation f u)).toList
  | .inverse _ _ => []
  | .ring a _ _ o => ringEquations f a o
  | .root r => r.equations f

end SymbolNorm

/-- **A normalizer described per symbol**: a map from the theory's symbols to how normalization
treats each, by its entries, in any order, of distinct symbols. -/
structure SymbolNormalizer (TSig : GTermSignature) where
  /-- each symbol of the theory, with how normalization treats it -/
  entries : List (TSig.FunSym × SymbolNorm TSig)
  /-- the symbols are distinct -/
  nodup : (entries.map (·.1)).Nodup

namespace SymbolNormalizer

variable (P : SymbolNormalizer TSig)

/-- How normalization treats `f`, `none` for a symbol outside the theory. -/
def lookup (f : TSig.FunSym) : Option (SymbolNorm TSig) :=
  (P.entries.find? fun e => decide (e.1 = f)).map (·.2)

/-- **The normalizing constructor without merges**, by which a merge's result is normalized. -/
@[noinline] def baseTop : NormConstructor TSig := fun f args =>
  match P.lookup f with
  | some k => k.withoutMerge.apply (fun g => (P.lookup g).map (·.withoutMerge))
      (fun g bs => .func g bs) f args
  | none => .func f args

/-- **The normalizing constructor.** -/
@[noinline] def top : NormConstructor TSig := fun f args =>
  match P.lookup f with
  | some k => k.apply P.lookup P.baseTop f args
  | none => .func f args

/-- Argument-wise heads: every symbol outside the theory. -/
@[noinline] def isOpaque (f : TSig.FunSym) : Bool := !P.entries.any fun e => e.1 == f

/-- The theory's symbols (`Theories.SymbolNormalizer.layer`), as a closure the search runs
natively: a criterion's layer test. -/
@[noinline] def inLayer (f : TSig.FunSym) : Bool := !P.isOpaque f

/-- Shape-preserving heads: every symbol but those of the theory whose normalization may change
the head or the arity. -/
@[noinline] def shapeSafe (f : TSig.FunSym) : Bool :=
  !P.entries.any fun e => e.1 == f && !e.2.keepsShape

/-- Heads that keep their arguments: the kept symbols. -/
@[noinline] def keepsArgs (f : TSig.FunSym) : Bool :=
  P.entries.any fun e => e.1 == f && e.2 matches .kept

/-- The unions: the AC-only symbols, which the engine's AC code normalizes. -/
def unions : List TSig.FunSym :=
  P.entries.filterMap fun e => if e.2 matches .acOnly then some e.1 else none

/-- **A group without a merge at `op`, with inverse `i` and unit `u` kept.** -/
def groupAtB (op i u : TSig.FunSym) : Bool :=
  (match P.lookup op with
    | some (.group i' u' none) => decide (i' = i) && decide (u' = u)
    | _ => false) &&
  (match P.lookup i with
    | some (.inverse m u') => decide (m = op) && decide (u' = u)
    | _ => false) &&
  (match P.lookup u with
    | some .kept => true
    | _ => false)

/-- **The groups**: one per entry of a group without a merge whose inverse and unit are the
group's (`groupAtB`), one per entry of a group with a linear merge into `g`, `g` keyed, and one
per entry that cancels equal atoms with its unit kept, every element its own inverse.

A group with a merge is recorded as not torsion-free (`torsionFree`), so the root of an equation
in it is no step.  Its keyed atoms count in no degree, and the group's steps take two of them for
two atoms: where their keys may coincide (`henc(?x, ?k)·henc(?y, ~k) = henc(~z, ~k)`), the
solution that makes them one (`?k = ~k`) comes from the group's table (`groupTable?`). -/
def groups : List (SymbolGroup TSig) :=
  P.entries.filterMap fun e => match e.2 with
    | .group i u none => if P.groupAtB e.1 i u then some ⟨e.1, some i, u, []⟩ else none
    | .group i u (some (.linear g _ _ _ none)) => some ⟨e.1, some i, u, [g]⟩
    | .ac u (some .cancel) => if P.lookup u matches some .kept then some ⟨e.1, none, u, []⟩ else none
    | _ => none

/-- **The rings**: one per entry of a commutative ring's product. -/
def rings : List (SymbolRing TSig) :=
  P.entries.filterMap fun e => match e.2 with
    | .ring a n z o => some ⟨e.1, a, n, z, o⟩
    | _ => none

/-- **The torsion-free groups**: those with an inverse and without a merge. -/
@[noinline] def torsionFree (G : SymbolGroup TSig) : Bool := G.hasInverse && G.keyed.isEmpty

/-- **The tower heads**: the symbols of a group's action that distributes over no symbol. -/
@[noinline] def towerHead (f : TSig.FunSym) : Bool :=
  match P.lookup f with
  | some (.root (.action (.group _ _ _) _ none)) => true
  | _ => false

/-- The AC symbols. -/
def acDecls : List (AC.SpineDecl TSig) :=
  P.entries.filterMap fun e => if e.2.isAC then some ⟨e.1⟩ else none

theorem acDecls_pairwise :
    ∀ (es : List (TSig.FunSym × SymbolNorm TSig)), (es.map (·.1)).Nodup →
      (es.filterMap fun e => if e.2.isAC then some (⟨e.1⟩ : AC.SpineDecl TSig) else none).Pairwise
        fun a b => a.head ≠ b.head
  | [], _ => .nil
  | e :: es, h => by
      rw [List.map_cons, List.nodup_cons] at h
      have ih := acDecls_pairwise es h.2
      have hne : ∀ d ∈ es.filterMap
          (fun e => if e.2.isAC then some (⟨e.1⟩ : AC.SpineDecl TSig) else none), e.1 ≠ d.head := by
        intro d hd heq
        obtain ⟨e', he', hd'⟩ := List.mem_filterMap.mp hd
        split at hd'
        · cases hd'; exact h.1 (heq ▸ List.mem_map_of_mem he')
        · cases hd'
      rw [List.filterMap_cons]
      split
      · exact ih
      · next b hb =>
          split at hb
          · cases hb; exact List.pairwise_cons.mpr ⟨hne, ih⟩
          · cases hb

/-- **The equations besides AC that the table stands for**, entry by entry. -/
def equations : Equations TSig := P.entries.flatMap fun e => e.2.equations e.1

/-- **AC for the AC symbols**, as the engine's AC declarations. -/
def acSpec : AC.ACSpec TSig where
  decls := P.acDecls
  decls_nodup := acDecls_pairwise P.entries P.nodup

end SymbolNormalizer

/-! ## Reading a table off the equations -/

/-- **A table read off a theory's equations**, with the equations it does not stand for. -/
structure FromEquations (TSig : GTermSignature) where
  /-- the table -/
  table : SymbolNormalizer TSig
  /-- the equations neither AC for the table's AC symbols nor one the table stands for -/
  unrecognized : Equations TSig

namespace FromEquations

variable (E : Equations TSig)

/-- `u` when the unit law `f(x, u) = x` is among the equations. -/
def unit? (f : TSig.FunSym) : Option TSig.FunSym :=
  E.findSome? fun e =>
    match e.1 with
    | .func _ [_, .func u []] => if e = SymbolNorm.unitEquation f u then some u else none
    | _ => none

/-- The merge at the AC symbol `f` with unit `u`, by the first equation `f(p₁, p₂) = r` that is
a linear one in the first argument of a binary symbol or `cancel`'s, or else has `p₁` and `p₂` no
variables (a rule). -/
def merge? (f u : TSig.FunSym) : Option (MergeForm TSig) :=
  E.findSome? fun e =>
    match e with
    | (.func f' [l@(.func g [_, _]), r@(.func _ [_, _])], res@(.func _ [.func h [_, _], _])) =>
        if (MergeForm.linear g 2 0 h none).equation f u = some e then some (.linear g 2 0 h none)
        else if f' = f then some (.rule ⟨l, r, res⟩) else none
    | (.func _ [.metaVar _, .metaVar _], .func _ []) =>
        if MergeForm.cancel.equation f u = some e then some .cancel else none
    | (.func f' [l@(.func _ _), r@(.func _ _)], res) =>
        if f' = f then some (.rule ⟨l, r, res⟩) else none
    | _ => none

/-- **The entry of `f`**: AC when AC for `f` is among the equations, with its unit and merge when
a unit law is; rules at the root, the equations whose left side `f` heads, when there are some;
kept otherwise. -/
def entry (f : TSig.FunSym) : SymbolNorm TSig :=
  if (AC.SpineDecl.equations ⟨f⟩).all (· ∈ E) then
    match unit? E f with
    | some u => .ac u (merge? E f u)
    | none => .acOnly
  else
    match E.filter fun e => match e.1 with | .func g _ => decide (g = f) | _ => false with
    | [] => .kept
    | rs => .root (.rules rs)

end FromEquations

/-- **The table of the symbols `syms` read off the equations `E`**, each oriented left to right
(`FromEquations.entry`), and the equations of no recognized shape. -/
def SymbolNormalizer.ofEquations (syms : List TSig.FunSym) (h : syms.Nodup) (E : Equations TSig) :
    FromEquations TSig :=
  let P : SymbolNormalizer TSig := ⟨syms.map fun f => (f, FromEquations.entry E f), by
    simpa [List.map_map, Function.comp_def] using h⟩
  ⟨P, E.filter fun e => !decide (e ∈ P.acSpec.equations ++ P.equations)⟩

end Tamalean.Engine
