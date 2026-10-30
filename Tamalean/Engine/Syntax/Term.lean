module

public import Lean
public import Tamalean.Engine.Syntax.Evaluated

/-!
# Terms over a user-declared function signature

Tamarin terms are fresh names, public constants, and applications of function
symbols.  Function symbols are *not* built into the framework: a protocol
declares them (with arities) in its `GTermSignature` — `hash`, `senc`, `pair`
are ordinary user-declared symbols of arity 1, 2, 2.

The term algebra here is free.  Interpretations of function symbols (intruder
deduction capabilities, equations such as `sdec(senc(m,k),k) = m`) are provided
separately at the semantics layer; the framework will ship standard reusable
theories (pairing, symmetric encryption, hashing) a protocol can opt into.

Arities are a well-formedness check (`GTerm.wellFormed`), not enforced by the
types.
-/

@[expose] public section

namespace Tamalean.Core

/-- A protocol's function vocabulary: function symbols with arities.
`FunSym` is typically a small enum defined by the protocol author. -/
structure GTermSignature where
  FunSym : Type
  funArity : FunSym → Nat
  /-- Display name, also used by DSL layers later. -/
  funName : FunSym → String
  [deqFun : DecidableEq FunSym]
  /-- Enumeration of all function symbols, e.g. for generating the attacker's
      construction rules (the attacker can apply any function). -/
  funSymbols : List FunSym
  /-- The enumeration is complete.  For enum-like symbol types the default
      tactic discharges this automatically. -/
  funSymbols_complete : ∀ f, f ∈ funSymbols := by (intro f; cases f <;> simp)
  /-- Destructor symbols (`fst`, `snd`, `sdec`, …): interpreted by the
      signature's subterm-convergent rewrite rules (`GRewriteRule`) rather than
      free constructors.

      **Stage-1 limitation (no stuck terms):** destructor symbols may not occur
      in any premise/action/conclusion pattern of a protocol rule
      (`GProtocolRule.valid`), nor of the default attacker's rules — they exist
      only inside rewrite rules, from which the attacker's deduction steps are
      generated.  A term like `fst(x)` with `x` not (known to be) a pair is
      "stuck", and protocols cannot send stuck terms.  In a registry whose every
      rule is constructor-only (`GRuleRegistry.constructorOnlyB`) every term
      occurring in a trace is constructor-built, hence already in normal form.
      Lifting this (terms modulo the rewrite system, variant-based matching) is
      a planned later stage. -/
  isDestructor : FunSym → Bool := fun _ => false

-- specifies that a DecidableEq instance is available for a GTermSignature by using
-- the deqFun field, which will be derived for each GTermSignature instance.
instance (TSig : GTermSignature) : DecidableEq TSig.FunSym := TSig.deqFun

/-- Terms over a term signature: fresh names (`~n`), public constants (`$c`),
and function applications. -/
inductive GTerm (TSig : GTermSignature) where
  | fresh : Nat → GTerm TSig
  | const : String → GTerm TSig
  | func : (f : TSig.FunSym) → (args : List (GTerm TSig)) → GTerm TSig

namespace GTerm

variable {TSig : GTermSignature}

-- `deriving DecidableEq` does not support nested inductives; write it manually
-- as mutual recursion with list equality.
mutual

def decEq : (a b : GTerm TSig) → Decidable (a = b)
  | .fresh n, .fresh m =>
    if h : n = m then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
  | .const s, .const s' =>
    if h : s = s' then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
  | .func f args, .func g bs =>
    if hf : f = g then
      match decEqList args bs with
      | isTrue hl => isTrue (by rw [hf, hl])
      | isFalse hl => isFalse (fun heq => by injection heq; contradiction)
    else isFalse (fun heq => by injection heq; contradiction)
  | .fresh _, .const _ => isFalse (fun h => nomatch h)
  | .fresh _, .func _ _ => isFalse (fun h => nomatch h)
  | .const _, .fresh _ => isFalse (fun h => nomatch h)
  | .const _, .func _ _ => isFalse (fun h => nomatch h)
  | .func _ _, .fresh _ => isFalse (fun h => nomatch h)
  | .func _ _, .const _ => isFalse (fun h => nomatch h)

def decEqList : (as bs : List (GTerm TSig)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match decEq a b, decEqList as bs with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (fun heq => by injection heq; contradiction)
    | _, isFalse h2 => isFalse (fun heq => by injection heq; contradiction)
  | [], _ :: _ => isFalse (fun h => nomatch h)
  | _ :: _, [] => isFalse (fun h => nomatch h)

end

instance : DecidableEq (GTerm TSig) := decEq

-- Custom induction principle for the nested inductive: the `func` case gets the
-- inductive hypothesis for every argument (the `GTermPattern.inductionOn` of
-- `Pattern.lean`, one constructor lighter).
mutual

/-- Custom induction principle for the nested inductive. -/
theorem inductionOn {motive : GTerm TSig → Prop}
    (fresh : ∀ n, motive (.fresh n))
    (const : ∀ s, motive (.const s))
    (func : ∀ f args, (∀ a ∈ args, motive a) → motive (.func f args)) :
    (t : GTerm TSig) → motive t
  | .fresh n => fresh n
  | .const s => const s
  | .func f args => func f args (inductionOnList fresh const func args)

theorem inductionOnList {motive : GTerm TSig → Prop}
    (fresh : ∀ n, motive (.fresh n))
    (const : ∀ s, motive (.const s))
    (func : ∀ f args, (∀ a ∈ args, motive a) → motive (.func f args)) :
    (ts : List (GTerm TSig)) → ∀ a ∈ ts, motive a
  | [], _, ha => nomatch ha
  | t :: ts, a, ha =>
    match List.mem_cons.mp ha with
    | Or.inl heq => heq ▸ inductionOn fresh const func t
    | Or.inr hmem => inductionOnList fresh const func ts a hmem

end

def IsFresh : GTerm TSig → Prop
  | .fresh _ => True
  | _ => False

def IsConst : GTerm TSig → Prop
  | .const _ => True
  | _ => False

instance : DecidablePred (IsFresh (TSig := TSig)) := fun t =>
  match t with
  | .fresh _ => isTrue trivial
  | .const _ => isFalse id
  | .func _ _ => isFalse id

instance : DecidablePred (IsConst (TSig := TSig)) := fun t =>
  match t with
  | .const _ => isTrue trivial
  | .fresh _ => isFalse id
  | .func _ _ => isFalse id

mutual

/-- Every function symbol is applied to the declared number of arguments. -/
def wellFormed : GTerm TSig → Bool
  | .fresh _ => true
  | .const _ => true
  | .func f args => args.length == TSig.funArity f && wellFormedList args

def wellFormedList : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => wellFormed t && wellFormedList ts

end

mutual

/-- No destructor symbol occurs anywhere in the term (the term cannot be or
contain a "stuck" destructor application). -/
def constructorOnly : GTerm TSig → Bool
  | .fresh _ => true
  | .const _ => true
  | .func f args => !TSig.isDestructor f && constructorOnlyList args

def constructorOnlyList : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => constructorOnly t && constructorOnlyList ts

end

mutual

def toString : GTerm TSig → String
  | .fresh n => s!"~{natNumeral n}"
  | .const s => s!"${s}"
  | .func f args => s!"{TSig.funName f}({joinSep ", " (toStringList args)})"

def toStringList : List (GTerm TSig) → List String
  | [] => []
  | t :: ts => toString t :: toStringList ts

end

instance : ToString (GTerm TSig) := ⟨toString⟩

theorem fresh_const_distinct {t1 t2 : GTerm TSig} :
    t1.IsFresh → t2.IsConst → t1 ≠ t2 := by
  unfold IsFresh IsConst
  grind

/-- A fresh term is not a function application -/
theorem IsFresh.not_func {t : GTerm TSig} (hfr : t.IsFresh) :
    ∀ f args, t ≠ .func f args := by
  unfold IsFresh at hfr
  cases t <;> simp_all

/-- A fresh term is not a constant -/
theorem IsFresh.not_const {t : GTerm TSig} (hfr : t.IsFresh) : ¬t.IsConst := by
  unfold IsFresh IsConst at *
  cases t <;> simp_all

/-- `sub` occurs as a subterm of the ground term `t`. -/
inductive IsSubterm :
    GTerm TSig → GTerm TSig → Prop
  | refl (t : GTerm TSig) : GTerm.IsSubterm t t
  | func {sub : GTerm TSig} {f : TSig.FunSym} {args : List (GTerm TSig)} {a : GTerm TSig}
      (ha : a ∈ args) (h : GTerm.IsSubterm sub a) : GTerm.IsSubterm sub (.func f args)

theorem IsSubterm.trans {a b c : GTerm TSig} (h1 : GTerm.IsSubterm a b) (h2 : GTerm.IsSubterm b c) :
    GTerm.IsSubterm a c := by
  induction h2 with
  | refl => exact h1
  | func ha _ ih => exact .func ha ih

/-- **Freshness is structural.**  A compound term is never a subterm of a fresh atom —
`GTerm.fresh` has no arguments to recurse into.  This is the ground-term (dependent-type)
form of the sort information: a bare-variable output that is fresh cannot contain a compound,
with no separate predicate needed. -/
theorem IsSubterm.not_fresh {f : TSig.FunSym} {args : List (GTerm TSig)} {n : Nat} :
    ¬ GTerm.IsSubterm (.func f args) (.fresh n) := by
  intro h; cases h

/-- Dually, a compound is never a subterm of a constant. -/
theorem IsSubterm.not_const {f : TSig.FunSym} {args : List (GTerm TSig)} {c : String} :
    ¬ GTerm.IsSubterm (.func f args) (.const c) := by
  intro h; cases h

/-- A compound term is a subterm only of a compound term (the leaf cases of the self-anchoring
induction): if `func …` is a subterm of `o`, then `o` is itself a `func`. -/
theorem IsSubterm.compound_of {f : TSig.FunSym} {args : List (GTerm TSig)} {o : GTerm TSig}
    (h : GTerm.IsSubterm (.func f args) o) : ∃ g oargs, o = .func g oargs := by
  cases o with
  | fresh n => exact absurd h GTerm.IsSubterm.not_fresh
  | const c => exact absurd h GTerm.IsSubterm.not_const
  | func g oargs => exact ⟨g, oargs, rfl⟩

/-- A direct argument is a subterm. -/
theorem IsSubterm.of_mem {a : GTerm TSig} {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h : a ∈ args) : IsSubterm a (.func f args) :=
  .func h (.refl a)

end GTerm

end Tamalean.Core
