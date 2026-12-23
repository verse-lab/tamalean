module

public import Tamalean.Engine.Theory.DHGroupNormalize
public import Tamalean.Engine.Normalized.DestructorFree
public import Tamalean.Engine.Normalized.Carrier

/-!
# The multiplication restriction, as a check on a registry's rules

Tamarin's normal-form conditions on the attacker's Diffie–Hellman steps are complete for the
models whose rules do not multiply: the protocols the CSF'12 paper calls `*`-restricted (§V-C-1),
which Tamarin checks as a well-formedness condition of a theory (`multRestrictedReport'` in
`lib/theory/src/Theory/Tools/Wellformedness.hs`).  What the conditions need of a model is the
factor invariant, and this module states the check on the shape of a rule under which
`FactorInvariant.lean` proves it, as Booleans the kernel evaluates.  It asks what the proof
needs, and nothing that could be dropped: for each thing it asks, the tests have a rule that
fails by it alone and a run of the rule on which the invariant fails
(`Test/Theories/DHFactorInvariant.lean`).

A rule is **multiplication restricted** (`multRestricted`) when every term it concludes is
`covered`.  A conclusion term is read at its accessible positions only, those not under an
exponent, since the invariant speaks of no other: an exponent of a conclusion may hold anything,
a product or a variable that no premise has.  The term at an accessible position is

* **given** to the rule (`given`): a term that a premise exposes, or one the attacker can make
  before the step by multiplying (`multipliable`), built by `mult`, `inv` and `one` from the terms
  of the rule's `KU`, `KD` and `In` premises (`knownTerms`), each as a whole; or
* a variable of sort public or fresh; or
* an application that is no product, with its arguments covered, of an exponentiation the base
  alone.

So `[Fr(~x), Fr(~y)] --> [Out('g'^(~x*~y))]`, `[In(x), In(y)] --> [Out(h(x*inv(y)))]` and
`[!Pk(A, 'g'^e)] --> [Out('g'^e)]` pass, and `[Fr(~x), Fr(~y)] --> [Out(~x*~y)]` does not: nobody
knows `~x` before the step.

What is given is read **modulo the group laws** of `mult`, `inv` and `one`, over the factors as
they are written (`pflat`, `sameProduct`).  A term is given when it is equal, so read, to a term
that a premise exposes or to the inverse of one; and when a power of it is equal to a term the
attacker can make (`rooted`), so that its exponents are a rational combination of those of the
known terms.  So `[In(x*y)] --> [Out(y*x)]` passes, and so does `[In(x*y), In(x)] --> [Out(y)]`,
which divides one received term by the other.  The combination is looked for by an elimination
without fractions (`eliminate`), whose result is checked, not trusted, and which gives up where
the root or a power of a known term would exceed `eliminateBound`: the term is then not given by
it.

A premise term exposes itself and what its arguments expose (`exposed`): below a symbol at which
the carrier normalizes argument-wise, below `inv`, and in the base of an exponentiation, since an
instance of the premise keeps the factors of such an argument.  It exposes nothing in an exponent,
below `mult`, or below another symbol of the theory, a destructor or the head of a ground equation
(`GTheory.argwise`).  So `[In('g'^e)] --> [Out(e)]` does not pass: an instance of it sends the
exponent `a*b` of a received `'g'^(a*b)`, a product whose factors nobody knows.  Nor does
`[In(x*y)] --> [Out(x)]`, whose instance at `x := a*inv(b)`, `y := b` reads `In(a)` and sends
`a*inv(b)`.

The term of an `In` premise is one the attacker knows where the attacker alone sends
(`sendsKnown`): every rule of the registry that concludes `In(t)` has `t` as the term of a `KU`,
`KD` or `In` premise, or as a product or an inverse of such terms.  That is so of `isend`, the
one rule of a model that concludes an `In` fact; in a registry where it is not, the `In` premises
are left out of the known terms.

The attacker's own rules are checked with the model's, and all pass: `ku_mult`, `d_mult_0` and
`d_mult_1` multiply the terms of two `KU` or `KD` premises.  The check on a registry
(`multRestrictedB`) asks it of every rule; `unrestrictedRules` names the rules that fail it.

Where the check differs from `multRestrictedReport'`: that one reads the exponents of a
conclusion too, admits no product in a conclusion, and takes an inverse or an exponentiation of a
premise as a whole.  Here `mult` is among the symbols of the theory in a premise, as in the
paper's definition, so that a product there exposes no factor.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Engine.Theories.DHGroup
open Tamalean.Engine

variable {TSig : GTermSignature} [Destructors TSig]
  {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## No product at an accessible position -/

mutual

/-- No product at an accessible position of the term: a binary `mult` occurs in exponents
only. -/
def multFree (exp mult : TSig.FunSym) : GTerm TSig → Bool
  | .fresh _ => true
  | .const _ => true
  | .func f [b, e] =>
      decide (f ≠ mult) && multFree exp mult b && (decide (f = exp) || multFree exp mult e)
  | .func _ args => multFreeList exp mult args

def multFreeList (exp mult : TSig.FunSym) : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => multFree exp mult t && multFreeList exp mult ts

end

/-! ## What the premises expose -/

/-- **The applications of the theory that keep the factors of their first argument**: the inverse
of a term, and an exponentiation of it.  `rest` is the number of the other arguments. -/
def keepsFirst (S : Symbols TSig) (f : TSig.FunSym) (rest : Nat) : Bool :=
  (decide (f = S.inv) && rest == 0) || (decide (f = S.exp) && rest == 1)

mutual

/-- **What a premise term exposes**: the term itself and what its arguments expose, below a
symbol at which the carrier normalizes argument-wise (`argwise`), below `inv`, and in the base of
an exponentiation.  Any other application of a symbol of the theory is exposed as a whole, with
nothing below it, and so is the exponent of an exponentiation. -/
def exposed (S : Symbols TSig) (argwise : TSig.FunSym → Bool) :
    GTermPattern TSig → List (GTermPattern TSig)
  | .metaVar x => [.metaVar x]
  | .fresh n => [.fresh n]
  | .const c => [.const c]
  | .func f [] => [.func f []]
  | .func f (a :: as) => .func f (a :: as) ::
      (if argwise f then exposed S argwise a ++ exposedList S argwise as
       else if keepsFirst S f as.length then exposed S argwise a else [])

def exposedList (S : Symbols TSig) (argwise : TSig.FunSym → Bool) :
    List (GTermPattern TSig) → List (GTermPattern TSig)
  | [] => []
  | p :: ps => exposed S argwise p ++ exposedList S argwise ps

end

/-! ## Terms, modulo the group laws -/

/-- **The signed bag of a pattern**, as `gflat` reads a term: a binary `mult` concatenates, a
unary `inv` swaps numerator and denominator, `one` is empty, and anything else is a numerator
atom. -/
def pflat (S : Symbols TSig) :
    GTermPattern TSig → List (GTermPattern TSig) × List (GTermPattern TSig)
  | .func f [a, b] =>
      if f = S.mult then ((pflat S a).1 ++ (pflat S b).1, (pflat S a).2 ++ (pflat S b).2)
      else ([.func f [a, b]], [])
  | .func f [a] => if f = S.inv then (pflat S a).swap else ([.func f [a]], [])
  | .func f [] => if f = S.one then ([], []) else ([.func f []], [])
  | p => ([p], [])

/-- **Two patterns are equal modulo the group laws**, over their atoms as written: the two
signed bags are the same quotient. -/
def sameProduct (S : Symbols TSig) (p q : GTermPattern TSig) : Bool :=
  ((pflat S p).1 ++ (pflat S q).2).isPerm ((pflat S p).2 ++ (pflat S q).1)

/-- The `n`-th power of a pattern. -/
def ppow (S : Symbols TSig) (p : GTermPattern TSig) : Nat → GTermPattern TSig
  | 0 => .func S.one []
  | n + 1 => .func S.mult [p, ppow S p n]

/-! ## What the attacker can make by multiplying -/

/-- **A term the attacker can make by multiplying**: one it knows (`known`), or a product, an
inverse or the unit of such terms.  What `ku_mult` and `ku_inv` build from the known terms. -/
def multipliable (S : Symbols TSig) (known : List (GTermPattern TSig)) : GTermPattern TSig → Bool
  | .func f [a, b] => known.contains (.func f [a, b]) ||
      (decide (f = S.mult) && multipliable S known a && multipliable S known b)
  | .func f [a] => known.contains (.func f [a]) || (decide (f = S.inv) && multipliable S known a)
  | .func f [] => known.contains (.func f []) || decide (f = S.one)
  | p => known.contains p

/-- A power with an integer exponent. -/
def ppowZ (S : Symbols TSig) (p : GTermPattern TSig) (z : Int) : GTermPattern TSig :=
  if z < 0 then .func S.inv [ppow S p z.natAbs] else ppow S p z.natAbs

/-- The product of the known terms, each to its power. -/
def powers (S : Symbols TSig) : List (GTermPattern TSig) → List Int → GTermPattern TSig
  | k :: ks, c :: cs => .func S.mult [ppowZ S k c, powers S ks cs]
  | _, _ => .func S.one []

/-- A row of the elimination: the exponents of a term over a list of atoms, and the powers of
the known terms in a product that has them. -/
abbrev Row : Type := List Int × List Int

/-- `a·r - c·pivot`, on both parts. -/
def Row.combine (a : Int) (r : Row) (c : Int) (pivot : Row) : Row :=
  (List.zipWith (fun x y => a * x - c * y) r.1 pivot.1,
    List.zipWith (fun x y => a * x - c * y) r.2 pivot.2)

/-- The first non-zero exponent of a row, with its position. -/
def Row.pivot? : List Int → Nat → Option (Nat × Int)
  | [], _ => none
  | x :: xs, i => if x = 0 then Row.pivot? xs (i + 1) else some (i, x)

/-- **The largest power the elimination returns**: where the root or a power of a known term
would be larger, it gives up. -/
def eliminateBound : Nat := 16

/-- The row with its exponents divided by `g`. -/
def Row.div (g : Nat) (r : Row) : Row :=
  if g ≤ 1 then r else (r.1.map (· / g), r.2.map (· / g))

/-- The greatest common divisor of a row's exponents and `n`. -/
def Row.gcd (n : Nat) (r : Row) : Nat :=
  (r.1 ++ r.2).foldl (fun g x => Nat.gcd g x.natAbs) n

/-- **Elimination**, without fractions: reduce the target by the rows, a pivot at a time.  The
target carries the power `n` of the term it started from: along the way the `n`-th power of that
term has the exponents `target.1` plus those of the product of the known terms to the powers
`-target.2`, so that it is that product once the exponents are zero.  A row, and the target with
its power, are divided by what divides all their exponents, which keeps the numbers small.  At
most `fuel` rows are used, and the result has no power above `eliminateBound`: otherwise the
elimination gives up, which bounds the terms that `rooted` builds from its result.  Nothing is
proved of it: `rooted` checks what it returns. -/
def eliminate : Nat → List Row → Row → Nat → Option (Nat × List Int)
  | fuel + 1, r :: rows, t, n =>
      match Row.pivot? r.1 0 with
      | none => eliminate fuel rows t n
      | some (i, x) =>
          -- the pivot row, with a positive exponent at `i`
          let r : Row := if x < 0 then (r.1.map (- ·), r.2.map (- ·)) else r
          let a : Int := x.natAbs
          let rows' := rows.map fun r' =>
            let r'' := Row.combine a r' (r'.1.getD i 0) r
            r''.div (r''.gcd 0)
          let t' := Row.combine a t (t.1.getD i 0) r
          let g := t'.gcd (n * x.natAbs)
          eliminate fuel rows' (t'.div g) (if g ≤ 1 then n * x.natAbs else n * x.natAbs / g)
  | _, _, t, n =>
      if t.1.all (· == 0) && n ≤ eliminateBound && t.2.all (·.natAbs ≤ eliminateBound) then
        some (n, t.2)
      else none

/-- **A root of a product of known terms**: a power `p^n`, `n ≥ 1`, is equal modulo the group
laws to a term the attacker can make by multiplying.  Then the exponents of `p` over the atoms
are a rational combination of the known terms'.  The elimination looks for such a combination,
with powers up to `eliminateBound`, and the power and the term it returns are checked here. -/
def rooted (S : Symbols TSig) (known : List (GTermPattern TSig)) (p : GTermPattern TSig) :
    Bool :=
  let atoms := (p :: known).flatMap fun q => (pflat S q).1 ++ (pflat S q).2
  let row : GTermPattern TSig → List Int := fun q =>
    atoms.map fun a => ((pflat S q).1.count a : Int) - ((pflat S q).2.count a : Int)
  let unit : Nat → List Int := fun j =>
    (List.range known.length).map fun i => if i = j then 1 else 0
  (eliminate known.length (known.zipIdx.map fun (k, j) => (row k, unit j))
      (row p, known.map fun _ => 0) 1).any
    fun (n, m) => n != 0 && multipliable S known (powers S known (m.map (- ·))) &&
      sameProduct S (ppow S p n) (powers S known (m.map (- ·)))

/-- **The term is given to the rule**, modulo the group laws: a premise exposes it, or its
inverse (`bound`); or the attacker can make it by multiplying the terms it knows (`known`), or a
power of it. -/
def given (S : Symbols TSig) (bound known : List (GTermPattern TSig))
    (p : GTermPattern TSig) : Bool :=
  bound.contains p || multipliable S known p ||
    bound.any (fun q => sameProduct S p q || sameProduct S p (.func S.inv [q])) ||
    rooted S known p

/-! ## What a conclusion may hold -/

mutual

/-- **A conclusion term is covered** by the terms given to the rule (`isGiven`) and the variables
`sorted` of sort public or fresh.  It is given; or a variable of such a sort; or a name; or an
application that is no product, whose arguments are covered, of an exponentiation the base
alone. -/
def covered (S : Symbols TSig) (isGiven : GTermPattern TSig → Bool) (sorted : List TermMetaId) :
    GTermPattern TSig → Bool
  | .metaVar x => sorted.contains x || isGiven (.metaVar x)
  | .fresh _ | .const _ => true
  | .func f [b, e] =>
      (decide (f ≠ S.mult) && covered S isGiven sorted b &&
        (decide (f = S.exp) || covered S isGiven sorted e)) || isGiven (.func f [b, e])
  | .func f args => coveredList S isGiven sorted args || isGiven (.func f args)

def coveredList (S : Symbols TSig) (isGiven : GTermPattern TSig → Bool)
    (sorted : List TermMetaId) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => covered S isGiven sorted p && coveredList S isGiven sorted ps

end

/-! ## The check -/

/-- The terms a rule's premises expose. -/
def exposedTerms (S : Symbols Sig.toGTermSignature) (argwise : Sig.FunSym → Bool)
    (r : GProtocolRule Sig) : List Sig.GTermPattern :=
  exposedList S argwise (r.premises.flatMap GFactPattern.termArgs)

/-- **The terms the attacker knows before the step**: the terms of the `KU` and `KD` premises,
and of the `In` premises where the attacker alone sends (`sent`). -/
def knownTerms (sent : Bool) (prems : List (GFactPattern Sig)) : List Sig.GTermPattern :=
  prems.filterMap fun G =>
    match G with
    | .KU p => some p
    | .KD p => some p
    | .In p => if sent then some p else none
    | _ => none

/-- **The attacker alone sends**: every rule that concludes `In(t)` has `t` as the term of a
`KU`, `KD` or `In` premise, as `isend` has, or as a term the attacker can make from such terms by
multiplying.  Then the signed atoms of the term of an `In` fact of a state are known in it, up to
inverse. -/
def sendsKnown (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Bool :=
  registry.rules.all fun lr => lr.rule.conclusions.all fun F =>
    match F with
    | .In p => multipliable S (knownTerms true lr.rule.premises) p
    | _ => true

/-- **The multiplication restriction** on one rule: every conclusion term is covered by what the
premises expose, by the terms the attacker knows before the step, and by the variables of sort
public or fresh (`GProtocolRule.pinnedMetas`).  `sent` says whether the terms of `In` premises
are known. -/
def multRestricted (S : Symbols Sig.toGTermSignature) (argwise : Sig.FunSym → Bool) (sent : Bool)
    (r : GProtocolRule Sig) : Bool :=
  (r.conclusions.flatMap GFactPattern.termArgs).all
    (covered S (given S (exposedTerms S argwise r) (knownTerms sent r.premises)) r.pinnedMetas)

/-- The check on one rule of a registry. -/
def ruleRestricted (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (r : GProtocolRule Sig) : Bool :=
  multRestricted S registry.theory.argwise (sendsKnown S registry) r

/-- **The multiplication restriction of a registry**: every rule, the attacker's included, is
multiplication restricted. -/
def multRestrictedB (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Bool :=
  registry.rules.all fun lr => ruleRestricted S registry lr.rule

/-- The rules that fail the check, by name: empty exactly when the registry passes. -/
def unrestrictedRules (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] :
    List String :=
  (registry.rules.filter fun lr => !ruleRestricted S registry lr.rule).map (·.name)

end Tamalean.Metatheory.Theories.DHGroup
