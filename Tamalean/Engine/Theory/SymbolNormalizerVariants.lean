module

public import Tamalean.Engine.Theory.SymbolNormalizer
public import Tamalean.Engine.Theory.Variants
public import Tamalean.Engine.Theory.Sums

/-!
# The variants of a table's rules at the root, and of its sums

A table (`SymbolNormalizer`) that rewrites a symbol `f` at the root by oriented equations
(`RootForm.rules`) gives `f` a table of variants (`SymbolNormalizer.variants`), at its declared
arity:

* one case per rule `f(p₁, …, pₙ) ⇒ r`: the argument patterns `pᵢ`, those at a symbol
  normalization may rewrite normal forms, and the result `r`;
* the case where no rule applies: `f(?0, …, ?n-1)`, a normal form, is the result.

On normal arguments the first rule that matches rewrites the application to its right side, a
normal form, and where none matches the application is one.  So the cases cover every
application (`SymbolVariants.Cover`), and the checker splits on them (`Reduction.variants`):
`hdec(henc(~v', pk(~k')), ?x)` equal to a fresh name splits into `?x = ~k'` with the name `~v'`,
and an irreducible decryption, which no name is.

The laws are proved once for every table
(`Tamalean/Metatheory/Theories/SymbolNormalizer/Variants.lean`), from facts about the rules that the
kernel decides (`ruleOk`): a symbol whose rules fail one gets no table.  The rules' variables on
the right are among those on the left; below the root of an argument pattern there are only
symbols normalization leaves alone (kept or foreign), so the normal forms of the arguments of a
case are its patterns at normal values and a rule still matches; and the two sides of a rule have
no common instance (`apart`), so the rule that matches first rewrites.

A sum with a unit gets a table that splits off one part at a time (`acTable?`), with its laws
in `Tamalean/Metatheory/Theories/SymbolNormalizer/SumVariants.lean`; a merge by a rule gets its
rule's case where the kernel decides what its laws need (`ruleMergeOk`), and no table where it
does not.  A sum that never cancels gets
a second table, for sort conditions (`sortTable?`).  A sum at which the table records a group gets
its group's moves and no table (`grouped`); a group with a merge gets both, its table bringing two
atoms of one key together (`groupTable?`), with its laws in
`Tamalean/Metatheory/Theories/SymbolNormalizer/GroupVariants.lean`.  A ring's product gets the
cases of a sum and those of the zero, a sum and a negation as an argument (`ringTable?`), with its
laws in `Tamalean/Metatheory/Theories/SymbolNormalizer/RingVariants.lean`.

An action (`RootForm.action`) gives its symbol Tamarin's variants of exponentiation
(`actionTable`), with a ring's zero exponent and a base at the AC symbol it distributes over
(`actionTableOf`, `actionVariants`), whose laws are proved once for every table too
(`Tamalean/Metatheory/Theories/SymbolNormalizer/ActionVariants.lean`).

Every entry must give its symbol search moves: a group's record, a table of variants, or none
needed (kept, AC only).  `withoutMoves` lists the entries whose computed mechanism does not exist,
as a merge or rules at the root given by a function, or a rule that fails the kernel's checks; the
frontend rejects a model whose base theory's table has one.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {TSig : GTermSignature}

namespace SymbolNormalizer

mutual

/-- **Two patterns are apart**: no valuation gives them one instance.  A metavariable is apart from
an application it occurs in, a name from an application or another name, and two applications
are apart where their symbols or numbers of arguments differ or two arguments are apart. -/
def apart : GTermPattern TSig → GTermPattern TSig → Bool
  | .metaVar x, .func g qs => (GTermPattern.func g qs).metas.contains x
  | .func f ps, .metaVar x => (GTermPattern.func f ps).metas.contains x
  | .metaVar _, _ | _, .metaVar _ => false
  | .fresh n, .fresh m => n != m
  | .const s, .const t => s != t
  | .func f ps, .func g qs => !decide (f = g) || apartList ps qs
  | _, _ => true

/-- `apart`, argument by argument: lists of different lengths, or two arguments at one position
apart. -/
def apartList : List (GTermPattern TSig) → List (GTermPattern TSig) → Bool
  | [], [] => false
  | p :: ps, q :: qs => apart p q || apartList ps qs
  | _, _ => true

end

variable (P : SymbolNormalizer TSig)

mutual

/-- Every application in the pattern is at a symbol that normalization leaves alone: a kept
symbol or one outside the theory. -/
def keptPat : GTermPattern TSig → Bool
  | .func g qs => (P.keepsArgs g || P.isOpaque g) && keptPatList qs
  | _ => true

/-- `keptPat`, argument by argument. -/
def keptPatList : List (GTermPattern TSig) → Bool
  | [] => true
  | q :: qs => keptPat q && keptPatList qs

end

/-- An argument pattern of a rule whose instances' normal forms, when normal at the root, are the
pattern at normal values: below its root, only symbols normalization leaves alone. -/
def keptBelow : GTermPattern TSig → Bool
  | .func _ qs => keptPatList P qs
  | _ => true

/-- Whether the pattern is an application. -/
def isApp : GTermPattern TSig → Bool
  | .func _ _ => true
  | _ => false

/-- An argument pattern whose instances a case asks to be normal at the root: an application of a
symbol normalization may rewrite there (not kept, in the theory). -/
def rootRewritable : GTermPattern TSig → Bool
  | .func g _ => !(P.keepsArgs g || P.isOpaque g)
  | _ => false

/-- The rules that can rewrite an application of `f` to `n` arguments: those whose left side is
one. -/
def firingRules (f : TSig.FunSym) (n : Nat) (rs : List (GTermPattern TSig × GTermPattern TSig)) :
    List (GTermPattern TSig × GTermPattern TSig) :=
  rs.filter fun e => match e.1 with
    | .func g ps => decide (g = f) && ps.length == n
    | _ => false

/-- **What the laws of a rule's case need**: the right side's variables are the left side's, the
argument patterns have only symbols normalization leaves alone below their roots, and the two
sides are apart. -/
def ruleOk (e : GTermPattern TSig × GTermPattern TSig) : Bool :=
  e.2.metas.all (e.1.metas.contains ·) && apart e.1 e.2 &&
    match e.1 with
    | .func _ ps => ps.all (keptBelow P)
    | _ => false

/-- **The case of a rule** `f(p₁, …, pₙ) ⇒ r`: the argument patterns `pᵢ`, those at a symbol
normalization may rewrite normal forms, and the result `r`. -/
def ruleVariant (e : GTermPattern TSig × GTermPattern TSig) : Variant TSig :=
  match e.1 with
  | .func _ ps => { args := ps, normal := ps.filter (rootRewritable P), result := e.2 }
  | _ => { args := [], result := e.2 }

/-- The metavariables `?0, …, ?n-1`. -/
def argMetas (n : Nat) : List (GTermPattern TSig) := (List.range n).map fun i => .metaVar ⟨i⟩

/-- **The case where no rule applies**: `f(?0, …, ?n-1)` is a normal form, and the result. -/
def keepVariant (f : TSig.FunSym) (n : Nat) : Variant TSig :=
  { args := argMetas n, normal := [.func f (argMetas n)], result := .func f (argMetas n) }

/-- **The table of variants of `f`'s rules at the root**, at `n` arguments: a case per rule that
can rewrite the application, and the case where none does. -/
def rootTable (f : TSig.FunSym) (n : Nat) (rs : List (GTermPattern TSig × GTermPattern TSig)) :
    SymbolVariants TSig :=
  { sym := f, arity := n, cases := (firingRules f n rs).map (ruleVariant P) ++ [keepVariant f n] }

/-- The table of `f`'s rules at its declared arity, where the kernel decides what its laws need:
every rule's left side is an application, every rule that can rewrite an application passes
`ruleOk`, and the table mentions only the theory's symbols. -/
def rootTable? (f : TSig.FunSym) (rs : List (GTermPattern TSig × GTermPattern TSig)) :
    Option (SymbolVariants TSig) :=
  let V := rootTable P f (TSig.funArity f) rs
  if rs.all (fun e => isApp e.1) && (firingRules f (TSig.funArity f) rs).all (ruleOk P)
      && V.inTheory P.isOpaque then some V
  else none

/-! ## Sums, one part at a time

A normal sum at an associative and commutative symbol `f` with the unit `u` is its atoms, sorted
and nested to the left: `f(f(a, b), c)`.  The table of `f(x, y)` splits off one part at a time:
the unit on either side; a sum `y`, whose last part moves out, `f(f(x, y₁), y₂)`; a sum `x`,
likewise; two atoms in order, a normal form; two atoms out of order, whose normal form is the
other order; and two atoms that merge (`mergeCases`).  The cases of a sum `x` and of atoms out of
order may leave the application as it is (`Variant.mayKeep`). -/

/-- `?k`. -/
abbrev pv (k : Nat) : GTermPattern TSig := .metaVar ⟨k⟩

/-- The unit on the right: `f(?0, u) ↦ ?0`. -/
def unitRight (u : TSig.FunSym) : Variant TSig := { args := [pv 0, .func u []], result := pv 0 }

/-- The unit on the left: `f(u, ?0) ↦ ?0`. -/
def unitLeft (u : TSig.FunSym) : Variant TSig := { args := [.func u [], pv 0], result := pv 0 }

/-- A sum on the right, its last part moved out: `f(?0, f(?1, ?2)) ↦ f(f(?0, ?1), ?2)`. -/
def sumRight (f : TSig.FunSym) : Variant TSig :=
  { args := [pv 0, .func f [pv 1, pv 2]], normal := [.func f [pv 1, pv 2]],
    result := .func f [.func f [pv 0, pv 1], pv 2] }

/-- A sum on the left, its last part moved out: `f(f(?0, ?1), ?2) ↦ f(f(?0, ?2), ?1)`. -/
def sumLeft (f : TSig.FunSym) : Variant TSig :=
  { args := [.func f [pv 0, pv 1], pv 2], normal := [.func f [pv 0, pv 1]],
    result := .func f [.func f [pv 0, pv 2], pv 1], mayKeep := true }

/-- Two parts in order, a normal form: `f(?0, ?1)`. -/
def inOrder (f : TSig.FunSym) : Variant TSig :=
  { args := [pv 0, pv 1], normal := [.func f [pv 0, pv 1]], result := .func f [pv 0, pv 1] }

/-- Two parts out of order: `f(?0, ?1) ↦ f(?1, ?0)`, a normal form. -/
def swapped (f : TSig.FunSym) : Variant TSig :=
  { args := [pv 0, pv 1], normal := [.func f [pv 1, pv 0]], result := .func f [pv 1, pv 0],
    mayKeep := true }

/-- **The cases of a sum** at `f` with the unit `u`, but those of two atoms that merge. -/
def sumCases (f u : TSig.FunSym) : List (Variant TSig) :=
  [unitRight u, unitLeft u, sumRight f, sumLeft f, inOrder f, swapped f]

/-- Equal atoms cancel: `f(?0, ?0) ↦ u`. -/
def cancelCase (u : TSig.FunSym) : Variant TSig := { args := [pv 0, pv 0], result := .func u [] }

/-- The metavariables of the key of an atom of a linear merge, `?2, …, ?n`. -/
def keyMetas (n : Nat) : List (GTermPattern TSig) :=
  (List.range (n - 1)).map fun j => pv (j + 2)

/-- An atom of a linear merge at `g`: `v` at the `i`-th of `n` arguments, the key's metavariables
at the others. -/
def linAtom (g : TSig.FunSym) (n i : Nat) (v : GTermPattern TSig) : GTermPattern TSig :=
  .func g (argPut i v (keyMetas n))

/-- Two atoms of a linear merge: `f(g(…?0…), g(…?1…)) ↦ g(…h(?1, ?0)…)`. -/
def linearCase (g : TSig.FunSym) (n i : Nat) (h : TSig.FunSym) : Variant TSig :=
  { args := [linAtom g n i (pv 0), linAtom g n i (pv 1)],
    normal := [linAtom g n i (pv 0), linAtom g n i (pv 1)].filter (rootRewritable P),
    result := linAtom g n i (.func h [pv 1, pv 0]) }

/-- Normalization and the merges' normalizer without merges agree at `g` (`top`, `baseTop`): a
symbol outside the theory, or one whose entry has no merge and is no inverse. -/
def baseAgrees (g : TSig.FunSym) : Bool :=
  match P.lookup g with
  | none | some .kept | some (.ac _ none) | some .acOnly | some (.group _ _ none)
  | some (.ring _ _ _ _) | some (.root _) => true
  | _ => false

/-- An atom and an application of `g` at it: `f(?2, g(?2, ?1)) ↦ g(?2, h(?1, o))`. -/
def oneLeft (g h o : TSig.FunSym) : Variant TSig :=
  { args := [pv 2, .func g [pv 2, pv 1]], normal := [.func g [pv 2, pv 1]],
    result := .func g [pv 2, .func h [pv 1, .func o []]] }

/-- An application of `g` at an atom, and the atom: `f(g(?2, ?0), ?2) ↦ g(?2, h(o, ?0))`. -/
def oneRight (g h o : TSig.FunSym) : Variant TSig :=
  { args := [.func g [pv 2, pv 0], pv 2], normal := [.func g [pv 2, pv 0]],
    result := .func g [pv 2, .func h [.func o [], pv 0]] }

/-- An atom twice: `f(?2, ?2) ↦ g(?2, h(o, o))`. -/
def oneBoth (g h o : TSig.FunSym) : Variant TSig :=
  { args := [pv 2, pv 2], result := .func g [pv 2, .func h [.func o [], .func o []]] }

/-- **`g` is an action that distributes over `f`, with the absorbing base `u`.** -/
def actionOver (g f u : TSig.FunSym) : Bool :=
  match P.lookup g with
  | some (.root (.action _ n (some f'))) => decide (n = u) && decide (f' = f)
  | _ => false

/-- **The cases of a linear merge's `one`**, where an atom `t` stands for `g(t, one)`: none without
`one`; with it, where `g` is binary and linear in its second argument, an action that distributes
over the sum with its unit as the absorbing base (`actionOver`), and `one` is kept. -/
def oneCases (f u g : TSig.FunSym) (n i : Nat) (h : TSig.FunSym) :
    Option TSig.FunSym → Option (List (Variant TSig))
  | none => some []
  | some o =>
      if n == 2 && i == 1 && P.keepsArgs o && P.actionOver g f u then
        some [oneLeft g h o, oneRight g h o, oneBoth g h o]
      else none

mutual

/-- The pairs of metavariables at one position of two patterns. -/
def metaPairs : GTermPattern TSig → GTermPattern TSig → List (TermMetaId × TermMetaId)
  | .metaVar x, .metaVar y => [(x, y)]
  | .func _ ps, .func _ qs => metaPairsList ps qs
  | _, _ => []

/-- `metaPairs`, argument by argument. -/
def metaPairsList : List (GTermPattern TSig) → List (GTermPattern TSig) →
    List (TermMetaId × TermMetaId)
  | p :: ps, q :: qs => metaPairs p q ++ metaPairsList ps qs
  | _, _ => []

end

/-- The renaming of a merge rule's `left` into its `right`, read off the two. -/
def ruleRenaming (R : MergeRule TSig) (x : TermMetaId) : TermMetaId :=
  ((metaPairs R.left R.right).lookup x).getD x

/-- **`right` is `left` renamed** (`ruleRenaming`), one to one, the shared variables kept: an
atom with the key of one that matches `left` matches `right`. -/
def renamesLeft (R : MergeRule TSig) : Bool :=
  let ρ := ruleRenaming R
  decide (R.right = R.left.subst fun x => .metaVar (ρ x)) &&
    R.shared.all (fun x => decide (ρ x = x)) &&
    R.left.metas.all (fun x => decide (x ∈ R.shared) || !decide (ρ x ∈ R.left.metas)) &&
    R.left.metas.all fun x => R.left.metas.all fun y => !decide (ρ x = ρ y) || decide (x = y)

/-- **The case of a merge by a rule**, `f(right, left) ↦ result`: the sum merges two atoms with
one key matching the second to `left`. -/
def ruleCase (R : MergeRule TSig) : Variant TSig :=
  { args := [R.right, R.left], normal := [R.right, R.left].filter (rootRewritable P),
    result := R.result }

/-- **What the laws of a rule's case need**: `left` an application of a symbol that is neither the
sum nor its unit, `left` and `right` with only kept or foreign symbols below their roots, `right`
`left` renamed (`renamesLeft`), the result's variables theirs, and normalization agreeing with the
merges' at the result's symbols (`baseAgrees`).  A sum whose rule fails them gets no table. -/
def ruleMergeOk (f u : TSig.FunSym) (R : MergeRule TSig) : Bool :=
  (match R.left with
    | .func g _ => !decide (g = f) && !decide (g = u)
    | _ => false) &&
  keptBelow P R.left && keptBelow P R.right && renamesLeft R &&
  R.result.metas.all (fun x => decide (x ∈ R.left.metas ++ R.right.metas)) &&
  patInTheory (fun g => !P.baseAgrees g) R.result

/-- **The cases of two atoms that merge**, for the merges with such cases: none; equal atoms
that cancel; a linear merge at a symbol `g` that is neither the sum nor its unit, where
normalization agrees with the merge's at `g` and `h` (`baseAgrees`), with the cases of its `one`
(`oneCases`); and a rule that passes the checks (`ruleMergeOk`). -/
def mergeCases (f u : TSig.FunSym) : Option (MergeForm TSig) → Option (List (Variant TSig))
  | none => some []
  | some .cancel => some [cancelCase u]
  | some (.linear g n i h one) =>
      if !decide (g = f) && !decide (g = u) && decide (i < n) && P.baseAgrees g && P.baseAgrees h
      then (P.oneCases f u g n i h one).map (P.linearCase g n i h :: ·) else none
  | some (.rule R) => if P.ruleMergeOk f u R then some [P.ruleCase R] else none
  | some (.fn _) => none

/-- **The table of a sum** at `f` with the unit `u` and the merge `m`, where the merge has cases
and the table mentions only the theory's symbols. -/
def acTable? (f u : TSig.FunSym) (m : Option (MergeForm TSig)) : Option (SymbolVariants TSig) :=
  (P.mergeCases f u m).bind fun ms =>
    let V : SymbolVariants TSig := { sym := f, arity := 2, cases := sumCases f u ++ ms }
    if V.inTheory P.isOpaque then some V else none

/-! ## Sums that never cancel, for sort conditions

A sum with no merge, or with a linear merge or a rule into a kept symbol `g`, never cancels: two or
more parts add up to an application of the sum or of `g`, never to a name.  So a sum is a name only
where one part is the unit and the other the name.  Its table for sort conditions says so, with no
part moved out: the unit on either side, an irreducible sum, and an application of `g` where there
is a merge. -/

/-- An irreducible sum: `f(?0, ?1) = f(?2, ?3)`. -/
def sumNormal (f : TSig.FunSym) : Variant TSig :=
  { args := [pv 0, pv 1], eqs := [(.func f [pv 0, pv 1], .func f [pv 2, pv 3])],
    normal := [.func f [pv 2, pv 3]], result := .func f [pv 2, pv 3], mayKeep := true }

/-- The metavariables `?2, …, ?n+1`. -/
def mergedMetas (n : Nat) : List (GTermPattern TSig) := (List.range n).map fun j => pv (j + 2)

/-- An atom of the merge's `g`: `f(?0, ?1) = g(?2, …, ?n+1)`. -/
def sumMerged (f g : TSig.FunSym) (n : Nat) : Variant TSig :=
  { args := [pv 0, pv 1], eqs := [(.func f [pv 0, pv 1], .func g (mergedMetas n))],
    result := .func g (mergedMetas n), mayKeep := true }

/-- **The table of a sum that never cancels, for sort conditions** (`SymbolVariants.forSorts`):
at a sum without a merge, with a linear merge into a kept `g`, or with a rule that passes the checks
(`ruleMergeOk`) into a kept `g` other than the unit, where the table mentions only the theory's
symbols. -/
def sortTable? (f u : TSig.FunSym) (m : Option (MergeForm TSig)) : Option (SymbolVariants TSig) :=
  let merged : Option (List (Variant TSig)) := match m with
    | none => some []
    | some (.linear g n _ _ _) => if P.keepsArgs g then some [sumMerged f g n] else none
    | some (.rule R) =>
        match R.result with
        | .func g ps =>
            if P.ruleMergeOk f u R && P.keepsArgs g && !decide (g = u) then
              some [sumMerged f g ps.length]
            else none
        | _ => none
    | some _ => none
  merged.bind fun ms =>
    let V : SymbolVariants TSig :=
      { sym := f, arity := 2, cases := [unitRight u, unitLeft u, sumNormal f] ++ ms,
        forSorts := true }
    if V.inTheory P.isOpaque then some V else none

/-- **The chain of a sum that never cancels** (`SumLevel`), of `fuel` levels at most: at a sum
without a merge, its level; at a sum whose atoms merge linearly into a kept symbol, with no `one`,
its level, then the chain of the sum of the values where there is one.  A merge adds the values
without merges (`baseTop`), as the next level reads them. -/
def sumChain : Nat → TSig.FunSym → Option (List (SumLevel TSig))
  | 0, _ => none
  | fuel + 1, f =>
      match P.lookup f with
      | some (.ac u none) => some [⟨f, u, none⟩]
      | some (.ac u (some (.linear g _ i h none))) =>
          if P.keepsArgs g then some (⟨f, u, some (g, i)⟩ :: (sumChain fuel h).getD []) else none
      | _ => none

/-- The chains of the table's sums that never cancel (`GTheory.sums`). -/
def sumChains : List (List (SumLevel TSig)) :=
  P.entries.filterMap fun e => P.sumChain P.entries.length e.1

/-! ## A ring's product, one part at a time

A normal product at a commutative ring's `f` with the unit `o`, over the group `a` with the
inverse `ng` and the unit `z`, is a monomial: its atoms, sorted and nested to the left, as a sum
that never merges.  The table of `f(x, y)` has the cases of a sum at `f` and `o`, and where an
argument is the zero, a sum at `a` or a negation, the case that absorbs or distributes over it,
taking one part of the sum at a time.

The table covers every application, so the search is complete modulo termination; it does not
terminate in general.  Equations in a commutative ring include Diophantine equations, which no
procedure decides: on `f(?0, n)` equal to a name `m`, a sum for `?0` distributes, and each part's
product is split again. -/

/-- The zero on the right: `f(?0, z) ↦ z`. -/
def zeroRight (z : TSig.FunSym) : Variant TSig :=
  { args := [pv 0, .func z []], result := .func z [] }

/-- The zero on the left: `f(z, ?0) ↦ z`. -/
def zeroLeft (z : TSig.FunSym) : Variant TSig :=
  { args := [.func z [], pv 0], result := .func z [] }

/-- A sum on the right, distributed: `f(?0, a(?1, ?2)) ↦ a(f(?0, ?1), f(?0, ?2))`. -/
def distRight (f a : TSig.FunSym) : Variant TSig :=
  { args := [pv 0, .func a [pv 1, pv 2]], normal := [.func a [pv 1, pv 2]],
    result := .func a [.func f [pv 0, pv 1], .func f [pv 0, pv 2]] }

/-- A sum on the left, distributed: `f(a(?0, ?1), ?2) ↦ a(f(?0, ?2), f(?1, ?2))`. -/
def distLeft (f a : TSig.FunSym) : Variant TSig :=
  { args := [.func a [pv 0, pv 1], pv 2], normal := [.func a [pv 0, pv 1]],
    result := .func a [.func f [pv 0, pv 2], .func f [pv 1, pv 2]] }

/-- A negation on the right: `f(?0, ng(?1)) ↦ ng(f(?0, ?1))`. -/
def negRight (f ng : TSig.FunSym) : Variant TSig :=
  { args := [pv 0, .func ng [pv 1]], normal := [.func ng [pv 1]],
    result := .func ng [.func f [pv 0, pv 1]] }

/-- A negation on the left: `f(ng(?0), ?1) ↦ ng(f(?0, ?1))`. -/
def negLeft (f ng : TSig.FunSym) : Variant TSig :=
  { args := [.func ng [pv 0], pv 1], normal := [.func ng [pv 0]],
    result := .func ng [.func f [pv 0, pv 1]] }

/-- **The cases of a ring's product**: a sum's at `f` and `o`, then the zero, a sum at `a` and a
negation on either side. -/
def ringCases (f a ng z o : TSig.FunSym) : List (Variant TSig) :=
  sumCases f o ++
    [zeroRight z, zeroLeft z, distRight f a, distLeft f a, negRight f ng, negLeft f ng]

/-- **The table of a ring's product**, where it mentions only the theory's symbols. -/
def ringTable? (f a ng z o : TSig.FunSym) : Option (SymbolVariants TSig) :=
  let V : SymbolVariants TSig := { sym := f, arity := 2, cases := ringCases f a ng z o }
  if V.inTheory P.isOpaque then some V else none

/-! ## A group with a merge, two atoms of one key

A group with a linear merge into `g` is recorded as a group (`groups`), whose steps take two
atoms of `g` for two atoms where their keys may coincide.  Its table has the merge's case
(`linearCase`), a sum on either side, which brings any two parts of a sum next to each other,
and the case that may keep the application (`groupKeep`), so it covers every application.  A
normal sum has two atoms of one key next to each other nowhere, and no sum as its last part:
the merge's case and a sum on the right rewrite.

On `hadd(henc(?1, ?k), henc(?2, ~3)) = henc(~4, ~3)` the merge's case gives `?k = ~3` and
`henc(padd(?2, ?1), ~3) = henc(~4, ~3)`, which `henc`'s table and `solveFor` at `padd` solve.  The
split is made once per equation side and path (`Memo.variantSplit`), and as a sum's, only where
the last part is a name, an atom, or an application at a head the carrier normalizes argument-wise
or the group merges (`Search.boundedPart`): a longer sum is split as far as the context says what
its parts are.  The case that keeps the application leaves the group's steps, which take the two
atoms apart and may end at a leaf with no move: no closer counts keyed atoms. -/

/-- The application, which a case may keep: `f(?0, ?1)`. -/
def groupKeep (f : TSig.FunSym) : Variant TSig :=
  { args := [pv 0, pv 1], result := .func f [pv 0, pv 1], mayKeep := true }

/-- **The table of a group with a linear merge** at `f` with the inverse `i` and the unit `u`:
the merge's case (`mergeCases`), where `g` is not `i`, a sum on either side and the application
(`groupKeep`), where the table mentions only the theory's symbols. -/
def groupTable? (f i u : TSig.FunSym) (m : Option (MergeForm TSig)) :
    Option (SymbolVariants TSig) :=
  match m with
  | some (.linear g _ _ _ none) =>
      if decide (g = i) then none else
      (P.mergeCases f u m).bind fun ms =>
        let V : SymbolVariants TSig :=
          { sym := f, arity := 2, cases := ms ++ [sumRight f, sumLeft f, groupKeep f] }
        if V.inTheory P.isOpaque then some V else none
  | _ => none

/-- **A sum gets either its group's moves or tables**: the table records a group at `f` (`groups`:
equal atoms that cancel with the unit kept, as xor, or a group without a merge), whose moves cover
`f`, and `f` gets no table of variants.  A group with a merge gets both (`groupTable?`). -/
def grouped (f : TSig.FunSym) : Bool := P.groups.any fun G => decide (G.op = f)

/-- **The tables of variants of a table**: one per symbol with rules at the root that passes the
checks (`rootTable?`), one per sum with a unit and no group (`grouped`) whose merge has cases
(`acTable?`), followed by its table for sort conditions where it never cancels (`sortTable?`), one
per group with a linear merge (`groupTable?`), and one per ring's product (`ringTable?`). -/
def variants : List (SymbolVariants TSig) :=
  P.entries.flatMap fun e => match e.2 with
    | .root (.rules rs) => (rootTable? P e.1 rs).toList
    | .ac u m =>
      if P.grouped e.1 then [] else
      match acTable? P e.1 u m with
      | some V => V :: (sortTable? P e.1 u m).toList
      | none => []
    | .group i u m => (groupTable? P e.1 i u m).toList
    | .ring a ng z o => (ringTable? P e.1 a ng z o).toList
    | _ => []

section Action

variable (f m o n : TSig.FunSym)

/-- The exponent is the unit `o`: `f(?0, o)` is `?0`. -/
def actionUnitExponent : Variant TSig :=
  { args := [.metaVar ⟨0⟩, .func o []], result := .metaVar ⟨0⟩ }

/-- The base is the absorbing `n`, and so is the result. -/
def actionNeutralBase : Variant TSig :=
  { args := [.func n [], .metaVar ⟨1⟩], result := .func n [] }

/-- The base is the irreducible `f(?0, ?1)`, and `?1·?2` is `o`: the tower collapses to `?0`. -/
def actionCollapse : Variant TSig :=
  { args := [.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩]
    eqs := [(.func m [.metaVar ⟨1⟩, .metaVar ⟨2⟩], .func o [])]
    normal := [.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩]]
    result := .metaVar ⟨0⟩ }

/-- The base is the irreducible `f(?0, ?1)`, and with `?3 = ?1·?2` the result is the irreducible
`f(?0, ?3)`. -/
def actionTower : Variant TSig :=
  { args := [.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩]
    eqs := [(.metaVar ⟨3⟩, .func m [.metaVar ⟨1⟩, .metaVar ⟨2⟩])]
    normal := [.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func f [.metaVar ⟨0⟩, .metaVar ⟨3⟩]]
    result := .func f [.metaVar ⟨0⟩, .metaVar ⟨3⟩] }

/-- `f(?0, ?1)` is irreducible. -/
def actionIrreducible : Variant TSig :=
  { args := [.metaVar ⟨0⟩, .metaVar ⟨1⟩]
    normal := [.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩]]
    result := .func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩] }

/-- **The variants of a group's action** at `f`, of the product `m` with the unit `o`, with the
absorbing base `n`, over no symbol: Tamarin's variants of exponentiation with its normal-form
condition N1, in five cases. -/
def actionTable : SymbolVariants TSig :=
  { sym := f, arity := 2, cases := [actionUnitExponent o, actionNeutralBase n,
      actionCollapse f m o, actionTower f m, actionIrreducible f] }

/-- The exponent is the zero `zr`: `f(?0, zr)` is `n`. -/
def actionZeroExponent (zr : TSig.FunSym) : Variant TSig :=
  { args := [.metaVar ⟨0⟩, .func zr []], result := .func n [] }

/-- The base is the irreducible `g(?0, ?1)`, distributed:
`f(g(?0, ?1), ?2) ↦ g(f(?0, ?2), f(?1, ?2))`. -/
def actionDist (g : TSig.FunSym) : Variant TSig :=
  { args := [.func g [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩]
    normal := [.func g [.metaVar ⟨0⟩, .metaVar ⟨1⟩]]
    result :=
      .func g [.func f [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .func f [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] }

end Action

/-- The case of a ring's zero exponent. -/
def zeroExponentCases (n : TSig.FunSym) : Exponents TSig → List (Variant TSig)
  | .group _ _ _ => []
  | .ring _ _ zr _ _ => [actionZeroExponent n zr]

/-- **The variants of an action** at `f`, of the exponents `X`, with the absorbing base `n`,
distributing over `over`: Diffie–Hellman's five cases (`actionTable`), with a ring's zero exponent
after the unit exponent, and a base that is an application of `over`, distributed, before the
irreducible application. -/
def actionTableOf (f : TSig.FunSym) (X : Exponents TSig) (n : TSig.FunSym)
    (over : Option TSig.FunSym) : SymbolVariants TSig :=
  { sym := f, arity := 2, cases := actionUnitExponent X.one :: zeroExponentCases n X ++
      actionNeutralBase n :: actionCollapse f X.mult X.one :: actionTower f X.mult ::
      over.toList.map (actionDist f) ++ [actionIrreducible f] }

/-- **The exponents' product is the table's**: a group without a merge (`groupAtB`), or a ring. -/
def expsAtB : Exponents TSig → Bool
  | .group m i o => P.groupAtB m i o
  | .ring a ng z m o =>
      match P.lookup m with
      | some (.ring a' ng' z' o') => decide (a' = a) && decide (ng' = ng) && decide (z' = z) &&
          decide (o' = o)
      | _ => false

/-- **What the action at `f` distributes over is the table's**: no symbol, or an AC symbol with
the unit `n`, without a merge or with the linear merge in `f`'s exponent over the ring's sum. -/
def overAtB (f n : TSig.FunSym) (X : Exponents TSig) : Option TSig.FunSym → Bool
  | none => true
  | some g =>
      match P.lookup g, X with
      | some (.ac u none), _ => decide (u = n)
      | some (.ac u (some (.linear g' k i h (some o)))), .ring a _ _ _ o' =>
          decide (u = n) && decide (g' = f) && k == 2 && i == 1 && decide (h = a) && decide (o = o')
      | _, _ => false

/-- **The tables of variants of a table's actions**: one per action whose exponents' product
(`expsAtB`) and the symbol it distributes over (`overAtB`) are the table's, whose absorbing base is
kept, where the table mentions only the theory's symbols. -/
def actionVariants : List (SymbolVariants TSig) :=
  P.entries.filterMap fun e => match e.2 with
    | .root (.action X n over) =>
        if P.expsAtB X && P.keepsArgs n && P.overAtB e.1 n X over &&
            (actionTableOf e.1 X n over).inTheory P.isOpaque then
          some (actionTableOf e.1 X n over)
        else none
    | _ => none

/-! ## Every entry gives its symbol search moves -/

/-- **The symbols the table gives search moves**, by the mechanisms computed from their entries: a
kept symbol is taken apart, an AC-only one is a union (`unions`), a group's product and inverse
have its record (`groups`), and a symbol with a table of variants is split on it (`variants`,
`actionVariants`). -/
def moved : List TSig.FunSym :=
  P.entries.filterMap (fun e => if e.2 matches .kept then some e.1 else none) ++ P.unions ++
    P.groups.flatMap (fun G => G.op :: G.inv.toList) ++
    (P.variants ++ P.actionVariants).map (·.sym)

/-- A merge, in words. -/
def mergeWords (name : TSig.FunSym → String) : Option (MergeForm TSig) → String
  | none => ""
  | some (.linear g _ _ _ _) => s!" and a linear merge into `{name g}`"
  | some .cancel => " and equal atoms cancelling"
  | some (.rule _) => " and a merge by a rule"
  | some (.fn _) => " and a merge given by a function"

/-- An entry, in words. -/
def entryWords (name : TSig.FunSym → String) : SymbolNorm TSig → String
  | .kept => "kept"
  | .ac u m => s!"AC with the unit `{name u}`{mergeWords name m}"
  | .acOnly => "AC only"
  | .group i u m =>
      s!"a group with the inverse `{name i}` and the unit `{name u}`{mergeWords name m}"
  | .inverse m _ => s!"the inverse of `{name m}`"
  | .ring a _ _ o => s!"a ring's product with the unit `{name o}` over `{name a}`"
  | .root (.rules _) => "rules at the root"
  | .root (.fn _) => "rules at the root given by a function"
  | .root (.action _ n _) => s!"an action with the absorbing base `{name n}`"

/-- Why an entry outside `moved` gives its symbol no search moves, by what its kind needs. -/
def noMovesWhy : SymbolNorm TSig → String
  | .ac _ (some (.fn _)) | .root (.fn _) =>
      "a function has no patterns to build cases of variants from"
  | .ac _ _ => "the table records no group at it, and its merge has no cases of variants \
      (`SymbolNormalizer.mergeCases`) or its table names a symbol outside the theory"
  | .group _ _ _ => "the table records a group only without a merge, with its inverse and a kept \
      unit, or with a linear merge without `one`"
  | .inverse _ _ => "the table records no group with it as the inverse"
  | .root (.rules _) => "they fail the kernel's checks for a table of variants \
      (`SymbolNormalizer.rootTable?`)"
  | .root (.action _ _ _) => "its exponents, its absorbing base or the symbol it distributes over \
      are not the table's (`SymbolNormalizer.actionVariants`)"
  | _ => "its table names a symbol outside the theory"

/-- **The entries that give their symbols no search moves** (outside `moved`), each in words: its
symbol, the entry, and why. -/
def withoutMoves (name : TSig.FunSym → String) : List String :=
  let ms := P.moved
  P.entries.filterMap fun e =>
    if ms.contains e.1 then none
    else some s!"`{name e.1}`, {entryWords name e.2}: {noMovesWhy e.2}"

end SymbolNormalizer

end Tamalean.Engine
