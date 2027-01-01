module

public import Lean
public import Tamalean.Engine.Syntax.Destructors
public import Tamalean.Engine.Syntax.Evaluated
public import Tamalean.Spec.Model.Term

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

Arities are a well-formedness check (`GTerm.wellFormed`, in the specification), not enforced
by the types.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

/-- Two symbols compared by the signature's `deqFun`, borrowing the signature and the symbols:
the compiled code of the specification's instance (`@[csimp]`), which takes them over. -/
def symDecEq (TSig : @& GTermSignature) (a b : @& TSig.FunSym) : Decidable (a = b) :=
  TSig.deqFun a b

@[csimp] theorem instDecidableEqFunSym_eq_symDecEq :
    @instDecidableEqFunSym = @symDecEq := rfl

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine

namespace GTerm

variable {TSig : GTermSignature}

-- `deriving DecidableEq` does not support nested inductives; write it manually
-- as mutual recursion with list equality (kernel-reduces, so `decide` works).  The
-- specification does not use it, so it is here.  It decides ground terms and patterns alike,
-- borrowing them (`@&`), so that the compiled comparison updates no reference count.
mutual

def decEq {V : Type} [DecidableEq V] : (a b : @& GTerm TSig V) → Decidable (a = b)
  | .metaVar i, .metaVar j =>
    if h : i = j then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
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
  | .metaVar _, .fresh _ => isFalse (fun h => nomatch h)
  | .metaVar _, .const _ => isFalse (fun h => nomatch h)
  | .metaVar _, .func _ _ => isFalse (fun h => nomatch h)
  | .fresh _, .metaVar _ => isFalse (fun h => nomatch h)
  | .fresh _, .const _ => isFalse (fun h => nomatch h)
  | .fresh _, .func _ _ => isFalse (fun h => nomatch h)
  | .const _, .metaVar _ => isFalse (fun h => nomatch h)
  | .const _, .fresh _ => isFalse (fun h => nomatch h)
  | .const _, .func _ _ => isFalse (fun h => nomatch h)
  | .func _ _, .metaVar _ => isFalse (fun h => nomatch h)
  | .func _ _, .fresh _ => isFalse (fun h => nomatch h)
  | .func _ _, .const _ => isFalse (fun h => nomatch h)

def decEqList {V : Type} [DecidableEq V] : (as bs : @& List (GTerm TSig V)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match decEq a b, decEqList as bs with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (fun heq => by injection heq; contradiction)
    | _, isFalse h2 => isFalse (fun heq => by injection heq; contradiction)
  | [], _ :: _ => isFalse (fun h => nomatch h)
  | _ :: _, [] => isFalse (fun h => nomatch h)

end

instance {V : Type} [DecidableEq V] : DecidableEq (GTerm TSig V) := decEq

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

/-- A ground term has no variable to print. -/
instance : ToString Empty := ⟨nofun⟩

mutual

/-- A term as Tamarin prints it, its variables as their type prints them. -/
def toString {V : Type} [ToString V] : GTerm TSig V → String
  | .metaVar x => s!"{x}"
  | .fresh n => s!"~{natNumeral n}"
  | .const s => s!"${s}"
  | .func f args => s!"{TSig.funName f}({joinSep ", " (toStringList args)})"

def toStringList {V : Type} [ToString V] : List (GTerm TSig V) → List String
  | [] => []
  | t :: ts => toString t :: toStringList ts

end

instance {V : Type} [ToString V] : ToString (GTerm TSig V) := ⟨toString⟩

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

/-- A direct argument is a subterm. -/
theorem IsSubterm.of_mem {a : GTerm TSig} {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h : a ∈ args) : IsSubterm a (.func f args) :=
  .func h (.refl a)

end GTerm

end Tamalean.Spec

namespace Tamalean.Engine

/-! The engine's structural comparisons, borrowing their arguments: `beqB` decides equality, and
a `@[csimp]` lemma makes it the compiled code of the derived `DecidableEq` instance, whose
arguments are owned. -/

/-- Two lists compared element by element by `f`, borrowing them. -/
@[specialize] def listBeqB {α : Type} (f : α → α → Bool) : (as bs : @& List α) → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && listBeqB f as bs
  | _, _ => false

theorem listBeqB_iff {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true ↔ a = b) :
    ∀ as bs : List α, listBeqB f as bs = true ↔ as = bs
  | [], [] => by simp [listBeqB]
  | a :: as, b :: bs => by simp [listBeqB, hf, listBeqB_iff hf as bs]
  | [], _ :: _ => by simp [listBeqB]
  | _ :: _, [] => by simp [listBeqB]

/-- Two terms compared, borrowing them. -/
@[inline] def termBeqB {TSig : GTermSignature} {V : Type} [DecidableEq V]
    (a b : @& GTerm TSig V) : Bool :=
  @decide (a = b) (GTerm.decEq a b)

theorem termBeqB_iff {TSig : GTermSignature} {V : Type} [DecidableEq V] (a b : GTerm TSig V) :
    termBeqB a b = true ↔ a = b :=
  @decide_eq_true_iff (a = b) (GTerm.decEq a b)

/-- Two lists of terms compared, borrowing them. -/
@[inline] def termsBeqB {TSig : GTermSignature} {V : Type} [DecidableEq V]
    (as bs : @& List (GTerm TSig V)) : Bool :=
  @decide (as = bs) (GTerm.decEqList as bs)

theorem termsBeqB_iff {TSig : GTermSignature} {V : Type} [DecidableEq V]
    (as bs : List (GTerm TSig V)) : termsBeqB as bs = true ↔ as = bs :=
  @decide_eq_true_iff (as = bs) (GTerm.decEqList as bs)

end Tamalean.Engine
