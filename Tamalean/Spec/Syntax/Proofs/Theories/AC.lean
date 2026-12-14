module

public import Tamalean.Spec.Syntax.Theories.AC

/-!
# The equations of an associative and commutative symbol: the proofs

With `AC.equations f` among the equations, `f` is associative and commutative (`AC.assoc`,
`AC.comm`).  And `AC.equations f` proves exactly what the usual associativity and commutativity
equations prove (`AC.equationalEq_iff`, with `AC.assocCommEquations f`).  Proofs only: a reader of
the specification need not read this file.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

namespace Normalization

/-- Equality modulo `E` is equality modulo `E'` when every instance of every equation of `E` is
an equality modulo `E'`. -/
theorem EquationalEq.of_instances {TSig : GTermSignature} {E E' : Equations TSig}
    (hinst : ∀ lhs rhs, (lhs, rhs) ∈ E → ∀ tv, EquationalEq E' (lhs.eval tv) (rhs.eval tv))
    {s t : GTerm TSig} (h : EquationalEq E s t) : EquationalEq E' s t := by
  induction h using EquationalEq.rec
    (motive_2 := fun as bs _ => EquationalEqList E' as bs) with
  | refl t => exact .refl t
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr _ ih => exact .congr ih
  | equation hmem tv => exact hinst _ _ hmem tv
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂

end Normalization

namespace AC

/-- The usual equations of an associative and commutative `f`: `f(f(x, y), z) = f(x, f(y, z))`
and `f(x, y) = f(y, x)`. -/
def assocCommEquations {TSig : GTermSignature} (f : TSig.FunSym) : Equations TSig :=
  [ (.func f [.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩],
      .func f [.metaVar ⟨0⟩, .func f [.metaVar ⟨1⟩, .metaVar ⟨2⟩]]),
    (.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func f [.metaVar ⟨1⟩, .metaVar ⟨0⟩]) ]

/-- The valuation `?0 ↦ a`, `?1 ↦ b`, `?2 ↦ c`. -/
def valuation₃ {TSig : GTermSignature} (a b c : GTerm TSig) : TermValuation TSig :=
  fun i => match i.val with
    | 0 => a
    | 1 => b
    | _ => c

/-- The first equation of `AC.equations f`, at `a`, `b`, `c`. -/
theorem swap {TSig : GTermSignature} {E : Equations TSig} {f : TSig.FunSym}
    (h : equations f ⊆ E) (a b c : GTerm TSig) :
    EquationalEq E (.func f [.func f [a, b], c]) (.func f [.func f [a, c], b]) :=
  (EquationalEq.equation (h List.mem_cons_self) (valuation₃ a b c) :)

/-- `f` is commutative modulo every list of equations that contains `AC.equations f`. -/
theorem comm {TSig : GTermSignature} {E : Equations TSig} {f : TSig.FunSym}
    (h : equations f ⊆ E) (a b : GTerm TSig) :
    EquationalEq E (.func f [a, b]) (.func f [b, a]) :=
  (EquationalEq.equation (h (List.mem_cons_of_mem _ List.mem_cons_self)) (valuation₃ a b a) :)

/-- `f` is associative modulo every list of equations that contains `AC.equations f`:
`f(a, f(b, c))` is `f(f(b, c), a)` by commutativity, `f(f(b, a), c)` by the first equation, and
`f(f(a, b), c)` by commutativity inside. -/
theorem assoc {TSig : GTermSignature} {E : Equations TSig} {f : TSig.FunSym}
    (h : equations f ⊆ E) (a b c : GTerm TSig) :
    EquationalEq E (.func f [.func f [a, b], c]) (.func f [a, .func f [b, c]]) :=
  ((comm h a (.func f [b, c])).trans
    ((swap h b c a).trans (.congr (.cons (comm h b a) (.cons (.refl c) .nil))))).symm

/-- Associativity, from the usual equations. -/
theorem assoc' {TSig : GTermSignature} {f : TSig.FunSym} (a b c : GTerm TSig) :
    EquationalEq (assocCommEquations f) (.func f [.func f [a, b], c])
      (.func f [a, .func f [b, c]]) :=
  (EquationalEq.equation (E := assocCommEquations f) List.mem_cons_self (valuation₃ a b c) :)

/-- Commutativity, from the usual equations. -/
theorem comm' {TSig : GTermSignature} {f : TSig.FunSym} (a b : GTerm TSig) :
    EquationalEq (assocCommEquations f) (.func f [a, b]) (.func f [b, a]) :=
  (EquationalEq.equation (E := assocCommEquations f) (List.mem_cons_of_mem _ List.mem_cons_self)
    (valuation₃ a b a) :)

/-- The first equation of `AC.equations f`, from the usual equations: `f(f(a, b), c)` is
`f(a, f(b, c))`, then `f(a, f(c, b))` by commutativity inside, then `f(f(a, c), b)`. -/
theorem swap' {TSig : GTermSignature} {f : TSig.FunSym} (a b c : GTerm TSig) :
    EquationalEq (assocCommEquations f) (.func f [.func f [a, b], c])
      (.func f [.func f [a, c], b]) :=
  (assoc' a b c).trans
    ((EquationalEq.congr (.cons (.refl a) (.cons (comm' b c) .nil))).trans (assoc' a c b).symm)

/-- **`AC.equations f` proves exactly what associativity and commutativity prove.** -/
theorem equationalEq_iff {TSig : GTermSignature} (f : TSig.FunSym) {s t : GTerm TSig} :
    EquationalEq (equations f) s t ↔ EquationalEq (assocCommEquations f) s t := by
  constructor
  · refine EquationalEq.of_instances fun lhs rhs hmem tv => ?_
    simp only [equations, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact swap' (tv ⟨0⟩) (tv ⟨1⟩) (tv ⟨2⟩)
    · exact comm' (tv ⟨0⟩) (tv ⟨1⟩)
  · refine EquationalEq.of_instances fun lhs rhs hmem tv => ?_
    simp only [assocCommEquations, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact assoc (List.Subset.refl _) (tv ⟨0⟩) (tv ⟨1⟩) (tv ⟨2⟩)
    · exact comm (List.Subset.refl _) (tv ⟨0⟩) (tv ⟨1⟩)

end AC

end Tamalean.Core
