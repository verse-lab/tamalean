module

public import Tamalean.Engine.Theory.SymbolNormalizer
public import Tamalean.Engine.Theory.Variants

/-!
# The variants of a table's rules at the root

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

A group's action over no symbol (`RootForm.action`) gives its symbol Tamarin's variants of
exponentiation (`actionTable`, `actionVariants`), whose laws are proved once for every table too
(`Tamalean/Metatheory/Theories/SymbolNormalizer/RTheory.lean`).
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

/-- **The tables of variants of a table**: one per symbol with rules at the root that passes the
checks (`rootTable?`). -/
def variants : List (SymbolVariants TSig) :=
  P.entries.filterMap fun e => match e.2 with
    | .root (.rules rs) => rootTable? P e.1 rs
    | _ => none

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

end Action

/-- **The tables of variants of a table's group actions**: one per action over no symbol of a
group of the table (`groupAtB`) whose absorbing base is kept, where the table mentions only the
theory's symbols. -/
def actionVariants : List (SymbolVariants TSig) :=
  P.entries.filterMap fun e => match e.2 with
    | .root (.action (.group m i o) n none) =>
        if P.groupAtB m i o && P.keepsArgs n && (actionTable e.1 m o n).inTheory P.isOpaque then
          some (actionTable e.1 m o n)
        else none
    | _ => none

end SymbolNormalizer

end Tamalean.Engine
