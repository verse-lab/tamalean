module

public import Tamalean.Engine.Syntax.Pattern
public import Tamalean.Spec.Model.Formula

/-!
# Twins of term functions, written for the kernel

The kernel checks a plan by evaluating the checker, one unfolding of a definition at a time.  A
function compiled from structural recursion goes through `brecOn` and matcher auxiliaries at every
node of a term, and an equality decided through `DecidableEq` through the instance's own matchers;
the same function written with the type's recursor, with `Bool` tests (`Bool.rec`) and `Nat.beq`
on the numbers of identifiers, takes a third to a tenth of the unfoldings
(`bench/tracks/prims/REPORT.md`).

This file has such twins of three functions on terms, each with the equation that it is the
original: substitution (`GTerm.evalK`, `GTerm.evalK_eq`), the occurrence of a metavariable
(`GTermPattern.mentionsK`, `GTermPattern.mentionsK_eq`), and the equality of patterns
(`GTermPattern.beqK`, `GTermPattern.beqK_eq`).  `GTerm` is a nested inductive, so its recursor has
a motive for terms and one for lists of terms (`GTerm.rec`, `GTerm.rec_1`), and each twin comes
with its list version.  Compiled code cannot run a recursor: each twin is `noncomputable`, and
its equation with the original, as constants, is a `@[csimp]` theorem, so compiled code that
names a twin runs the original, by a proved replacement; only the kernel evaluates the
recursor.

No definition of the checker calls the twins; the checker's kernel form does
(`LeafPlanKernelFormUsing.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec.GTerm

variable {TSig : GTermSignature} {V W : Type}

/-- `GTerm.eval`, by the recursor. -/
noncomputable def evalK (t : GTerm TSig V) (σ : V → GTerm TSig W) : GTerm TSig W :=
  GTerm.rec (motive_1 := fun _ => GTerm TSig W) (motive_2 := fun _ => List (GTerm TSig W))
    (fun x => σ x) (fun n => .fresh n) (fun s => .const s) (fun f _ ih => .func f ih)
    [] (fun _ _ ih₁ ih₂ => ih₁ :: ih₂) t

/-- `GTerm.evalList`, by the recursor. -/
noncomputable def evalListK (ts : List (GTerm TSig V)) (σ : V → GTerm TSig W) :
    List (GTerm TSig W) :=
  GTerm.rec_1 (motive_1 := fun _ => GTerm TSig W) (motive_2 := fun _ => List (GTerm TSig W))
    (fun x => σ x) (fun n => .fresh n) (fun s => .const s) (fun f _ ih => .func f ih)
    [] (fun _ _ ih₁ ih₂ => ih₁ :: ih₂) ts

@[simp] theorem evalK_eq (t : GTerm TSig V) (σ : V → GTerm TSig W) : t.evalK σ = t.eval σ :=
  GTerm.rec (motive_1 := fun t => t.evalK σ = t.eval σ)
    (motive_2 := fun ts => evalListK ts σ = evalList ts σ)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun f args ih => by
      show GTerm.func f (evalListK args σ) = GTerm.func f (evalList args σ)
      rw [ih])
    rfl
    (fun a as ih₁ ih₂ => by
      show evalK a σ :: evalListK as σ = a.eval σ :: evalList as σ
      rw [ih₁, ih₂])
    t

@[simp] theorem evalListK_eq (ts : List (GTerm TSig V)) (σ : V → GTerm TSig W) :
    evalListK ts σ = evalList ts σ :=
  GTerm.rec_1 (motive_1 := fun t => t.evalK σ = t.eval σ)
    (motive_2 := fun ts => evalListK ts σ = evalList ts σ)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun f args ih => by
      show GTerm.func f (evalListK args σ) = GTerm.func f (evalList args σ)
      rw [ih])
    rfl
    (fun a as ih₁ ih₂ => by
      show evalK a σ :: evalListK as σ = a.eval σ :: evalList as σ
      rw [ih₁, ih₂])
    ts

/-- `evalK` is `eval`, as an equation of the two constants (for `kernel_form … using`). -/
@[csimp] theorem evalK_eqc : @evalK = @eval := by
  funext TSig V W t σ
  exact evalK_eq t σ

/-- `evalListK` is `evalList`, as an equation of the two constants. -/
@[csimp] theorem evalListK_eqc : @evalListK = @evalList := by
  funext TSig V W ts σ
  exact evalListK_eq ts σ

/-! ## The variables of a term -/

/-- `metas t ++ acc`, by the recursor: no list is appended. -/
noncomputable def metasAccK (t : GTerm TSig V) : List V → List V :=
  GTerm.rec (motive_1 := fun _ => List V → List V) (motive_2 := fun _ => List V → List V)
    (fun x acc => x :: acc) (fun _ acc => acc) (fun _ acc => acc) (fun _ _ ih => ih)
    (fun acc => acc) (fun _ _ ih₁ ih₂ acc => ih₁ (ih₂ acc)) t

/-- `metasList ts ++ acc`, by the recursor. -/
noncomputable def metasListAccK (ts : List (GTerm TSig V)) : List V → List V :=
  GTerm.rec_1 (motive_1 := fun _ => List V → List V) (motive_2 := fun _ => List V → List V)
    (fun x acc => x :: acc) (fun _ acc => acc) (fun _ acc => acc) (fun _ _ ih => ih)
    (fun acc => acc) (fun _ _ ih₁ ih₂ acc => ih₁ (ih₂ acc)) ts

theorem metasAccK_eq (t : GTerm TSig V) : ∀ acc, metasAccK t acc = metas t ++ acc :=
  GTerm.rec (motive_1 := fun t => ∀ acc, metasAccK t acc = metas t ++ acc)
    (motive_2 := fun ts => ∀ acc, metasListAccK ts acc = metasList ts ++ acc)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ ih acc => ih acc)
    (fun _ => rfl)
    (fun a as ih₁ ih₂ acc => by
      show metasAccK a (metasListAccK as acc) = (metas a ++ metasList as) ++ acc
      rw [ih₂, ih₁, List.append_assoc])
    t

theorem metasListAccK_eq (ts : List (GTerm TSig V)) :
    ∀ acc, metasListAccK ts acc = metasList ts ++ acc :=
  GTerm.rec_1 (motive_1 := fun t => ∀ acc, metasAccK t acc = metas t ++ acc)
    (motive_2 := fun ts => ∀ acc, metasListAccK ts acc = metasList ts ++ acc)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ ih acc => ih acc)
    (fun _ => rfl)
    (fun a as ih₁ ih₂ acc => by
      show metasAccK a (metasListAccK as acc) = (metas a ++ metasList as) ++ acc
      rw [ih₂, ih₁, List.append_assoc])
    ts

/-- `GTerm.metas`, by the recursor. -/
noncomputable def metasK (t : GTerm TSig V) : List V := metasAccK t []

/-- `GTerm.metasList`, by the recursor. -/
noncomputable def metasListK (ts : List (GTerm TSig V)) : List V := metasListAccK ts []

/-- `metasK` is `metas`, as an equation of the two constants. -/
@[csimp] theorem metasK_eqc : @metasK = @metas := by
  funext TSig V t
  show metasAccK t [] = metas t
  rw [metasAccK_eq, List.append_nil]

/-- `metasListK` is `metasList`, as an equation of the two constants. -/
@[csimp] theorem metasListK_eqc : @metasListK = @metasList := by
  funext TSig V ts
  show metasListAccK ts [] = metasList ts
  rw [metasListAccK_eq, List.append_nil]

end Tamalean.Spec.GTerm

/-! ## Equality of identifiers -/

namespace Tamalean.Spec

/-- The equality of two metavariables, decided by `Nat.beq` on their numbers. -/
def TermMetaId.decEqK (a b : TermMetaId) : Decidable (a = b) :=
  decidable_of_bool (Nat.beq a.val b.val) (by cases a; cases b; simp)

/-- `TermMetaId.decEqK` is the derived instance: two decisions of one proposition are equal. -/
theorem TermMetaId.decEqK_eqc : @TermMetaId.decEqK = @instDecidableEqTermMetaId := by
  funext a b
  exact Subsingleton.elim _ _

/-- The equality of two slots, decided by `Nat.beq` on their numbers. -/
def TimeMetaId.decEqK (a b : TimeMetaId) : Decidable (a = b) :=
  decidable_of_bool (Nat.beq a.val b.val) (by cases a; cases b; simp)

/-- `TimeMetaId.decEqK` is the derived instance. -/
theorem TimeMetaId.decEqK_eqc : @TimeMetaId.decEqK = @instDecidableEqTimeMetaId := by
  funext a b
  exact Subsingleton.elim _ _

end Tamalean.Spec

namespace Tamalean.Spec.GTermPattern

open Tamalean.Spec.GTerm (metas metasList)
open Tamalean.Engine

variable {TSig : GTermSignature}

/-- What compiled code runs for `mentionsK`. -/
def mentionsImpl (x : TermMetaId) (p : GTermPattern TSig) : Bool := (metas p).contains x
/-- What compiled code runs for `mentionsListK`. -/
def mentionsListImpl (x : TermMetaId) (ps : List (GTermPattern TSig)) : Bool :=
  (metasList ps).contains x

/-- `p.metas.contains x`, by the recursor, with no list of metavariables built. -/
noncomputable def mentionsK (x : TermMetaId) (p : GTermPattern TSig) : Bool :=
  GTerm.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
    (fun m => Nat.beq x.val m.val) (fun _ => false) (fun _ => false) (fun _ _ ih => ih)
    false (fun _ _ ih₁ ih₂ => Bool.rec ih₂ true ih₁) p

/-- `mentionsK` of some pattern of a list. -/
noncomputable def mentionsListK (x : TermMetaId) (ps : List (GTermPattern TSig)) : Bool :=
  GTerm.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
    (fun m => Nat.beq x.val m.val) (fun _ => false) (fun _ => false) (fun _ _ ih => ih)
    false (fun _ _ ih₁ ih₂ => Bool.rec ih₂ true ih₁) ps

private theorem beq_val (x m : TermMetaId) : Nat.beq x.val m.val = (x == m) := by
  cases x; cases m
  rw [Bool.eq_iff_iff]
  simp

private theorem rec_or (a b : Bool) : Bool.rec (motive := fun _ => Bool) b true a = (a || b) := by
  cases a <;> rfl

theorem mentionsK_eq (x : TermMetaId) (p : GTermPattern TSig) :
    mentionsK x p = (metas p).contains x :=
  GTerm.rec (motive_1 := fun p => mentionsK x p = (metas p).contains x)
    (motive_2 := fun ps => mentionsListK x ps = (metasList ps).contains x)
    (fun m => by
      show Nat.beq x.val m.val = (metas (GTerm.metaVar (TSig := TSig) m)).contains x
      rw [beq_val]; simp [metas]; rfl)
    (fun _ => rfl) (fun _ => rfl)
    (fun f args ih => ih)
    rfl
    (fun a as ih₁ ih₂ => by
      show Bool.rec (motive := fun _ => Bool) (mentionsListK x as) true (mentionsK x a)
        = (metas a ++ metasList as).contains x
      rw [rec_or, ih₁, ih₂]; simp)
    p

/-- `mentionsListK x ps` is `(metasList ps).contains x`. -/
theorem mentionsListK_eq (x : TermMetaId) (ps : List (GTermPattern TSig)) :
    mentionsListK x ps = (metasList ps).contains x :=
  GTerm.rec_1 (motive_1 := fun p => mentionsK x p = (metas p).contains x)
    (motive_2 := fun ps => mentionsListK x ps = (metasList ps).contains x)
    (fun m => by
      show Nat.beq x.val m.val = (metas (GTerm.metaVar (TSig := TSig) m)).contains x
      rw [beq_val]; simp [metas]; rfl)
    (fun _ => rfl) (fun _ => rfl)
    (fun f args ih => ih)
    rfl
    (fun a as ih₁ ih₂ => by
      show Bool.rec (motive := fun _ => Bool) (mentionsListK x as) true (mentionsK x a)
        = (metas a ++ metasList as).contains x
      rw [rec_or, ih₁, ih₂]; simp)
    ps

/-- `mentionsK` is `mentionsImpl`, as an equation of the two constants: compiled code runs
`mentionsImpl` for it (`csimp`). -/
@[csimp] theorem mentionsK_eqc : @mentionsK = @mentionsImpl := by
  funext TSig x p
  exact mentionsK_eq x p

/-- `mentionsListK` is `mentionsListImpl`, as an equation of the two constants (`csimp`). -/
@[csimp] theorem mentionsListK_eqc : @mentionsListK = @mentionsListImpl := by
  funext TSig x ps
  exact mentionsListK_eq x ps

/-! ## Equality -/

/-- What compiled code runs for `beqK`. -/
def beqImpl (p q : GTermPattern TSig) : Bool := decide (p = q)
/-- What compiled code runs for `beqListK`. -/
def beqListImpl (ps qs : List (GTermPattern TSig)) : Bool := decide (ps = qs)

/-- `decide (p = q)`, by the recursor, on the first pattern and then on the second, with the
numbers of two metavariables compared by `Nat.beq`. -/
noncomputable def beqK (p : GTermPattern TSig) : GTermPattern TSig → Bool :=
  GTerm.rec (motive_1 := fun _ => GTermPattern TSig → Bool)
    (motive_2 := fun _ => List (GTermPattern TSig) → Bool)
    (fun x q => GTerm.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Unit)
      (fun y => Nat.beq x.val y.val) (fun _ => false) (fun _ => false) (fun _ _ _ => false)
      () (fun _ _ _ _ => ()) q)
    (fun n q => GTerm.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Unit)
      (fun _ => false) (fun m => Nat.beq n m) (fun _ => false) (fun _ _ _ => false)
      () (fun _ _ _ _ => ()) q)
    (fun s q => GTerm.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Unit)
      (fun _ => false) (fun _ => false) (fun s' => decide (s = s')) (fun _ _ _ => false)
      () (fun _ _ _ _ => ()) q)
    (fun f _ ih q => GTerm.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Unit)
      (fun _ => false) (fun _ => false) (fun _ => false)
      (fun g qs _ => Bool.rec false (ih qs) (decide (f = g)))
      () (fun _ _ _ _ => ()) q)
    (fun qs => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) qs)
    (fun _ _ ih₁ ih₂ qs => List.rec (motive := fun _ => Bool) false
      (fun q qs' _ => Bool.rec false (ih₂ qs') (ih₁ q)) qs)
    p

/-- `decide (ps = qs)` for two lists of patterns, by the recursor. -/
noncomputable def beqListK (ps : List (GTermPattern TSig)) : List (GTermPattern TSig) → Bool :=
  GTerm.rec_1 (motive_1 := fun _ => GTermPattern TSig → Bool)
    (motive_2 := fun _ => List (GTermPattern TSig) → Bool)
    (fun x q => GTerm.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Unit)
      (fun y => Nat.beq x.val y.val) (fun _ => false) (fun _ => false) (fun _ _ _ => false)
      () (fun _ _ _ _ => ()) q)
    (fun n q => GTerm.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Unit)
      (fun _ => false) (fun m => Nat.beq n m) (fun _ => false) (fun _ _ _ => false)
      () (fun _ _ _ _ => ()) q)
    (fun s q => GTerm.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Unit)
      (fun _ => false) (fun _ => false) (fun s' => decide (s = s')) (fun _ _ _ => false)
      () (fun _ _ _ _ => ()) q)
    (fun f _ ih q => GTerm.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Unit)
      (fun _ => false) (fun _ => false) (fun _ => false)
      (fun g qs _ => Bool.rec false (ih qs) (decide (f = g)))
      () (fun _ _ _ _ => ()) q)
    (fun qs => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) qs)
    (fun _ _ ih₁ ih₂ qs => List.rec (motive := fun _ => Bool) false
      (fun q qs' _ => Bool.rec false (ih₂ qs') (ih₁ q)) qs)
    ps

private theorem rec_and (a b : Bool) : Bool.rec (motive := fun _ => Bool) false b a = (a && b) := by
  cases a <;> rfl

theorem beqK_eq (p q : GTermPattern TSig) : beqK p q = decide (p = q) :=
  GTerm.rec (motive_1 := fun p => ∀ q, beqK p q = decide (p = q))
    (motive_2 := fun ps => ∀ qs, beqListK ps qs = decide (ps = qs))
    (fun x q => by
      cases q with
      | metaVar y =>
          show Nat.beq x.val y.val = _
          rw [beq_val]; show decide (x = y) = _; simp
      | _ => rfl)
    (fun n q => by
      cases q with
      | fresh m => show Nat.beq n m = _; rw [Bool.eq_iff_iff]; simp
      | _ => rfl)
    (fun s q => by
      cases q with
      | const s' => show decide (s = s') = _; simp
      | _ => rfl)
    (fun f args ih q => by
      cases q with
      | func g qs =>
          show Bool.rec (motive := fun _ => Bool) false (beqListK args qs) (decide (f = g)) = _
          rw [ih, rec_and, Bool.eq_iff_iff]; simp
      | _ => rfl)
    (fun qs => by
      cases qs with
      | nil => show true = _; simp
      | cons q qs => show false = _; simp)
    (fun a as ih₁ ih₂ qs => by
      cases qs with
      | nil => show false = _; simp
      | cons q qs' =>
          show Bool.rec (motive := fun _ => Bool) false (beqListK as qs') (beqK a q) = _
          rw [ih₁, ih₂, rec_and, Bool.eq_iff_iff]; simp)
    p q

theorem beqListK_eq (ps qs : List (GTermPattern TSig)) : beqListK ps qs = decide (ps = qs) :=
  GTerm.rec_1 (motive_1 := fun p => ∀ q, beqK p q = decide (p = q))
    (motive_2 := fun ps => ∀ qs, beqListK ps qs = decide (ps = qs))
    (fun x q => by
      cases q with
      | metaVar y =>
          show Nat.beq x.val y.val = _
          rw [beq_val]; show decide (x = y) = _; simp
      | _ => rfl)
    (fun n q => by
      cases q with
      | fresh m => show Nat.beq n m = _; rw [Bool.eq_iff_iff]; simp
      | _ => rfl)
    (fun s q => by
      cases q with
      | const s' => show decide (s = s') = _; simp
      | _ => rfl)
    (fun f args ih q => by
      cases q with
      | func g qs =>
          show Bool.rec (motive := fun _ => Bool) false (beqListK args qs) (decide (f = g)) = _
          rw [ih, rec_and, Bool.eq_iff_iff]; simp
      | _ => rfl)
    (fun qs => by
      cases qs with
      | nil => show true = _; simp
      | cons q qs => show false = _; simp)
    (fun a as ih₁ ih₂ qs => by
      cases qs with
      | nil => show false = _; simp
      | cons q qs' =>
          show Bool.rec (motive := fun _ => Bool) false (beqListK as qs') (beqK a q) = _
          rw [ih₁, ih₂, rec_and, Bool.eq_iff_iff]; simp)
    ps qs

/-- `beqK` is `beqImpl`, as an equation of the two constants: compiled code runs `beqImpl` for it
(`csimp`). -/
@[csimp] theorem beqK_eqc : @beqK = @beqImpl := by
  funext TSig p q
  exact beqK_eq p q

/-- `beqListK` is `beqListImpl`, as an equation of the two constants (`csimp`). -/
@[csimp] theorem beqListK_eqc : @beqListK = @beqListImpl := by
  funext TSig ps qs
  exact beqListK_eq ps qs

/-- **The equality of patterns, decided by `beqK`**: an instance of the type of
`instDecidableEqGTermPattern`, for the kernel to evaluate in its place. -/
def decEqK (TSig : GTermSignature) : DecidableEq (GTermPattern TSig) := fun p q =>
  decidable_of_bool (beqK p q) (by rw [beqK_eq]; simp)

/-- `decEqK` is the instance it stands for, as an equation of the two constants: two decisions of
one proposition are equal. -/
theorem decEqK_eqc : @decEqK = @instDecidableEqGTermPattern := by
  funext TSig p q
  exact Subsingleton.elim _ _

end Tamalean.Spec.GTermPattern
