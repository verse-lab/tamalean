module

public import Tamalean.Metatheory.Theories.PerSymbol.Shapes

/-!
# Primitives, each proved once, and their union

A **primitive** (`Primitive`) is a piece of a table: the entries of its own symbols, the entries of
other primitives it reads (`deps`: a unit, a key, the group of an action), and the equations it
stands for besides AC (`rules`).  Its proof (`Primitive.fits`) holds in any table that holds its
entries and `deps`: its entries are primitives of the table (`Recognized`), a hand-written one
with its author's laws (`HandLaws`), each rule is one its entries agree on or an agreed rule, and
its entries' own equations are rules or hold (`Fits`).

There is one constructor per kind, proved once for any symbols: `free`, `ac`, `acUnit`, `xor`,
`acLinear`, `acLinearAction`, `group`, `groupLinear`, `ring`, `action`, `actionOver`, `rulesAt`
(decided per model, `rulesAtB`), and `hand` and `handGroup` for a hand-written entry, with its
author's laws.  Units, absorbing bases and keys are `free` primitives that others read as `deps`,
so two primitives can share one.

**The union** (`Primitive.laws`): the table of primitives with distinct symbols, whose `deps` are
among its entries, has its laws for equations that are AC at its AC symbols and rules the table
agrees on, among which are every primitive's (`laws_union`: exactly the primitives' rules).  The
tactic `primitive_laws` applies it, the rest by `simp`.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.PerSymbol

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open GTermPattern (x y z)

variable {TSig : GTermSignature}

variable (P : PerSymbol TSig) (E : Equations TSig) in
/-- **What a primitive's entries and rules satisfy in a table**: each entry is a primitive of the
table, a hand-written one with its laws; each rule is an equation an entry agrees on or an agreed
rule; and an entry's own equations are rules or rules at a root that hold. -/
structure Fits (entries : List (TSig.FunSym × SymbolNorm TSig)) (rules : Equations TSig) :
    Prop where
  recognized : ∀ e ∈ entries, Recognized P e.1 e.2
  hand : ∀ e ∈ entries, e.2.handWritten = true → HandLaws P E e.1 e.2
  agree : ∀ r ∈ rules, (∃ e ∈ entries, r ∈ agreeing e.1 e.2) ∨ AgreedRule P r
  stands : ∀ e ∈ entries, ∀ r ∈ e.2.equations e.1, r ∈ rules ∨ RuleHolds P rules [] e.1 e.2 r

/-- **A primitive**: the entries of its symbols, the entries of other primitives it reads, the
equations it stands for besides AC, and its proof in any table that holds both lists, for
equations among which are its rules and AC at its AC symbols. -/
structure Primitive (TSig : GTermSignature) where
  /-- the entries of its own symbols -/
  entries : List (TSig.FunSym × SymbolNorm TSig)
  /-- the entries of other primitives it reads -/
  deps : List (TSig.FunSym × SymbolNorm TSig)
  /-- the equations it stands for besides AC -/
  rules : Equations TSig
  /-- its proof, in any table that holds `entries` and `deps` -/
  fits : ∀ (P : PerSymbol TSig) (E : Equations TSig), (∀ e ∈ entries ++ deps, e ∈ P.entries) →
    (∀ r ∈ rules, r ∈ E) →
    (∀ e ∈ entries, e.2.isAC = true → ∀ r ∈ (⟨e.1⟩ : AC.SpineDecl TSig).equations, r ∈ E) →
    Fits P E entries rules

namespace Primitive

/-! ## Primitives of recognized entries -/

/-- **A primitive of recognized entries** standing for their equations: in any table that holds
the entries and `deps` they are primitives of it, none is hand-written, and their equations are
equations they agree on. -/
def ofEntries (entries deps : List (TSig.FunSym × SymbolNorm TSig))
    (hr : ∀ P : PerSymbol TSig, (∀ e ∈ entries ++ deps, e ∈ P.entries) →
      ∀ e ∈ entries, Recognized P e.1 e.2)
    (hh : ∀ e ∈ entries, e.2.handWritten = false)
    (ha : ∀ e ∈ entries, ∀ r ∈ e.2.equations e.1, r ∈ agreeing e.1 e.2) : Primitive TSig where
  entries := entries
  deps := deps
  rules := entries.flatMap fun e => e.2.equations e.1
  fits P _ hP _ _ :=
    { recognized := hr P hP
      hand := fun e he h => by simp [hh e he] at h
      agree := fun r hr' => by
        obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr'
        exact .inl ⟨e, he, ha e he r hre⟩
      stands := fun e he r hre => .inl (List.mem_flatMap.mpr ⟨e, he, hre⟩) }

/-- A primitive's entries and deps in a table, one membership at a time. -/
private theorem mem_of {entries deps : List (TSig.FunSym × SymbolNorm TSig)} {P : PerSymbol TSig}
    (hP : ∀ e ∈ entries ++ deps, e ∈ P.entries) {e : TSig.FunSym × SymbolNorm TSig}
    (he : e ∈ entries ++ deps) : e ∈ P.entries := hP e he

/-- **A free symbol**, left as it is. -/
def free (f : TSig.FunSym) : Primitive TSig :=
  ofEntries [(f, .kept)] [] (fun _ _ e he => by simp at he; subst he; trivial)
    (by simp [SymbolNorm.handWritten]) (by simp [SymbolNorm.equations])

/-- **An associative and commutative symbol**, with no unit. -/
def ac (f : TSig.FunSym) : Primitive TSig :=
  ofEntries [(f, .acOnly)] [] (fun _ _ e he => by simp at he; subst he; trivial)
    (by simp [SymbolNorm.handWritten]) (by simp [SymbolNorm.equations])

/-- **An associative and commutative symbol with the unit `u`**: `f(x, u) = x`. -/
def acUnit (f u : TSig.FunSym) : Primitive TSig :=
  ofEntries [(f, .ac u none)] [(u, .kept)]
    (fun _ hP e he => by simp at he; subst he; exact hP _ (by simp))
    (by simp [SymbolNorm.handWritten]) (by simp [agreeing])

/-- **xor's kind**: associative and commutative with the unit `u`, two equal atoms cancelling:
`f(x, u) = x`, `f(x, x) = u`.  The unit is read as a free symbol unless it is `f`. -/
def xor (f u : TSig.FunSym) : Primitive TSig :=
  ofEntries [(f, .ac u (some .cancel))] (if u = f then [] else [(u, .kept)])
    (fun _ hP e he => by
      simp at he; subst he
      by_cases h : u = f
      · exact .inr h
      · exact .inl (hP _ (by simp [h])))
    (by simp [SymbolNorm.handWritten]) (by simp [agreeing])

/-- **A linear merge at an AC symbol**: `f` associative and commutative with the unit `u`, and
`f(g(…x…), g(…y…)) = g(…h(x, y)…)`, `g` free of arity `n` linear in its `i`-th argument, `h`'s
entry `hk` AC with a unit or a group. -/
def acLinear (f u g : TSig.FunSym) (n i : Nat) (h : TSig.FunSym) (hk : SymbolNorm TSig)
    (hform : (∃ e, hk = .ac e none) ∨ ∃ i' e, hk = .group i' e none) (hi : i < n) :
    Primitive TSig :=
  ofEntries [(f, .ac u (some (.linear g n i h none)))] [(u, .kept), (g, .kept), (h, hk)]
    (fun _ hP e he => by
      simp at he; subst he
      refine ⟨hP _ (by simp), .inl ⟨hP _ (by simp), hi, rfl, ?_⟩⟩
      rcases hform with ⟨e, rfl⟩ | ⟨i', e, rfl⟩
      · exact ⟨e, .inl (hP _ (by simp))⟩
      · exact ⟨e, .inr ⟨i', hP _ (by simp)⟩⟩)
    (by simp [SymbolNorm.handWritten]) (by simp [agreeing])

/-- **A linear merge into an action**: `f` associative and commutative with the unit `u`, and
`f(g(b, x), g(b, y)) = g(b, a(x, y))`, `g` the action over the ring with the sum `a` that
distributes over `f`, with `g(t, o) = t`. -/
def acLinearAction (f u g a ng z m o : TSig.FunSym) : Primitive TSig :=
  ofEntries [(f, .ac u (some (.linear g 2 1 a (some o))))]
    [(u, .kept), (g, .root (.action (.ring a ng z m o) u (some f)))]
    (fun _ hP e he => by
      simp at he; subst he
      exact ⟨hP _ (by simp), .inr ⟨ng, z, m, o, hP _ (by simp), rfl, rfl, rfl⟩⟩)
    (by simp [SymbolNorm.handWritten]) (by simp [agreeing])

/-- **An abelian group**: the product `f`, its inverse `i` and the unit `u`, `f(x, u) = x` and
`f(x, i(x)) = u`; normal forms are Lankford's. -/
def group (f i u : TSig.FunSym) : Primitive TSig :=
  ofEntries [(f, .group i u none), (i, .inverse f u)] [(u, .kept)]
    (fun _ hP e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨hP _ (by simp), hP _ (by simp)⟩
      · exact ⟨none, hP _ (by simp)⟩)
    (by simp [SymbolNorm.handWritten])
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨fun r hr => ?_, by simp [SymbolNorm.equations]⟩
      simpa [agreeing] using groupEquations_sub_lankford (by simpa [SymbolNorm.equations] using hr))

/-- **A ring's product** `m` with the unit `o`, over the abelian group with the sum `a`, the
inverse `ng` and the unit `z`: `m(x, o) = x` and distributivity. -/
def ring (m a ng z o : TSig.FunSym) (hd : [a, ng, z, m, o].Nodup)
    (har : [a, ng, z, m, o].map TSig.funArity = [2, 1, 0, 2, 0]) : Primitive TSig :=
  ofEntries [(m, .ring a ng z o)] [(a, .group ng z none), (o, .kept)]
    (fun _ hP e he => by
      simp at he; subst he
      exact ⟨hP _ (by simp), hP _ (by simp), hd, har⟩)
    (by simp [SymbolNorm.handWritten]) (by simp [agreeing])

/-- The entry an action's exponents are. -/
def expsEntry : Exponents TSig → TSig.FunSym × SymbolNorm TSig
  | .group m i o => (m, .group i o none)
  | .ring a ng z m o => (m, .ring a ng z o)

theorem expsEntry_of_mem {P : PerSymbol TSig} :
    ∀ {X : Exponents TSig}, expsEntry X ∈ P.entries → ExpsEntry P X
  | .group _ _ _, h | .ring _ _ _ _ _, h => h

/-- **An action of the exponents `X`** at `f`, with the absorbing base `n`: `f(x, one) = x`,
`f(n, x) = n`, `f(f(x, y), z) = f(x, y·z)`, and at a ring's zero `f(x, zero) = n`. -/
def action (f : TSig.FunSym) (X : Exponents TSig) (n : TSig.FunSym) : Primitive TSig :=
  ofEntries [(f, .root (.action X n none))] [(n, .kept), expsEntry X]
    (fun _ hP e he => by
      simp at he; subst he
      exact ⟨hP _ (by simp), expsEntry_of_mem (hP _ (by simp)), trivial⟩)
    (by simp [SymbolNorm.handWritten]) (by simp [agreeing])

/-- **An action distributing over the AC symbol `g`** with the unit `n`, whose entry `gk` is AC
without a merge, or over a ring with the merge linear in the exponent: besides the action's
equations, `f(g(x, y), z) = g(f(x, z), f(y, z))`. -/
def actionOver (f : TSig.FunSym) (X : Exponents TSig) (n g : TSig.FunSym) (gk : SymbolNorm TSig)
    (hform : gk = .ac n none ∨
      ∃ a ng z m o, X = .ring a ng z m o ∧ gk = .ac n (some (.linear f 2 1 a (some o))))
    : Primitive TSig :=
  ofEntries [(f, .root (.action X n (some g)))] [(n, .kept), expsEntry X, (g, gk)]
    (fun _ hP e he => by
      simp at he; subst he
      refine ⟨hP _ (by simp), expsEntry_of_mem (hP _ (by simp)), ?_⟩
      rcases hform with rfl | ⟨a, ng, z, m, o, rfl, rfl⟩
      · exact .inl (hP _ (by simp))
      · exact .inr ⟨a, ng, z, m, o, rfl, hP _ (by simp)⟩)
    (by simp [SymbolNorm.handWritten]) (by simp [agreeing])

/-- Rules at the root `f` over the free symbols `K`, decided: each is `f(p…) = r`, the arguments
and the right side variables under `K`'s symbols, the right side's variables among the left
side's; the left sides clash pairwise. -/
def rulesAtB (f : TSig.FunSym) (rs : Equations TSig) (K : List TSig.FunSym) : Bool :=
  rs.all (simpleRuleB (fun g => decide (g ∈ K)) f) &&
    decide (rs.Pairwise fun a b => clash a.1 b.1 = true)

/-- **Rules at the root `f`** over the free symbols `K` (`rulesAtB`): an application of `f` is the
right side of the rule whose left side it matches. -/
def rulesAt (f : TSig.FunSym) (rs : Equations TSig) (K : List TSig.FunSym)
    (h : rulesAtB f rs K = true) : Primitive TSig :=
  ofEntries [(f, .root (.rules rs))] (K.map (·, .kept))
    (fun _ hP e he => by
      simp at he; subst he
      simp only [rulesAtB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      exact recognized_simple
        (fun r hr => simpleRule_of_check (fun g hg => hP _ (by simpa using hg)) (h.1 r hr)) h.2)
    (by simp [SymbolNorm.handWritten]) (by simp [agreeing])

theorem keptPats_linPats {P : PerSymbol TSig} {n i : Nat} {v : GTermPattern TSig}
    (hv : KeptPat P v) : KeptPats P (linPats n i v) :=
  keptPats_iff.mpr fun q hq => by
    rcases mem_argPut.mp hq with rfl | hq
    · exact hv
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq; trivial

/-- **An abelian group with a linear merge**: `group`'s equations and
`f(g(…x…), g(…y…)) = g(…h(x, y)…)`, `g` free of arity `n` linear in its `i`-th argument over the
abelian group `h` with the inverse `ih` and the unit `e`; `g(…e…) = u` is a rule at `g`. -/
def groupLinear (f iv u g : TSig.FunSym) (n i : Nat) (h ih e : TSig.FunSym) (hi : i < n) :
    Primitive TSig where
  entries := [(f, .group iv u (some (.linear g n i h none))), (iv, .inverse f u),
    (g, .root (.rules [unitRule g n i e u]))]
  deps := [(u, .kept), (h, .group ih e none), (e, .kept)]
  rules := (SymbolNorm.group iv u (some (.linear g n i h none))).equations f
  fits _ _ hP _ _ :=
    { recognized := fun en hen => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hen
        rcases hen with rfl | rfl | rfl
        · exact ⟨hP _ (by simp), hP _ (by simp), hi, rfl, ih, e, hP _ (by simp), hP _ (by simp)⟩
        · exact ⟨some (.linear g n i h none), hP _ (by simp)⟩
        · refine recognized_simple (fun r hr => ?_) (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          subst hr
          exact ⟨⟨_, rfl, keptPats_linPats ⟨hP _ (by simp), trivial⟩⟩, ⟨hP _ (by simp), trivial⟩,
            by simp [unitRule]⟩
      hand := fun en hen hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hen
        rcases hen with rfl | rfl | rfl <;> simp [SymbolNorm.handWritten] at hw
      agree := fun r hr => .inl ⟨_, List.mem_cons_self .., hr⟩
      stands := fun en hen r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hen
        rcases hen with rfl | rfl | rfl
        · exact .inl hr
        · simp [SymbolNorm.equations] at hr
        · simp only [SymbolNorm.equations, RootForm.equations, List.mem_cons, List.not_mem_nil,
            or_false] at hr
          subst hr
          exact .inr (.inr (.inl ⟨f, iv, u, g, n, i, h, ih, e, hP _ (by simp), hP _ (by simp),
            rfl⟩)) }

/-- **A hand-written entry** `k` at `f` (`SymbolNorm.handWritten`), reading `deps`, standing for
`rules`, among which are its equations: its laws, and the rules agreed, are its author's proof in
any table that holds it and `deps`. -/
def hand (f : TSig.FunSym) (k : SymbolNorm TSig) (hk : k.handWritten = true)
    (deps : List (TSig.FunSym × SymbolNorm TSig)) (rules : Equations TSig)
    (hst : ∀ r ∈ k.equations f, r ∈ rules)
    (laws : ∀ (P : PerSymbol TSig) (E : Equations TSig), (f, k) ∈ P.entries →
      (∀ e ∈ deps, e ∈ P.entries) → (∀ r ∈ rules, r ∈ E) →
      (k.isAC = true → ∀ r ∈ (⟨f⟩ : AC.SpineDecl TSig).equations, r ∈ E) →
      HandLaws P E f k ∧ ∀ r ∈ rules, AgreedRule P r) : Primitive TSig where
  entries := [(f, k)]
  deps := deps
  rules := rules
  fits P E hP hR hAC :=
    have hl := laws P E (hP _ (by simp)) (fun e he => hP e (by simp [he])) hR (hAC (f, k) (by simp))
    { recognized := fun e he => by simp at he; subst he; exact recognized_of_handWritten hk
      hand := fun e he _ => by simp at he; subst he; exact hl.1
      agree := fun r hr => .inr (hl.2 r hr)
      stands := fun e he r hr => by simp at he; subst he; exact .inl (hst r hr) }

/-- **A hand-written abelian group**: the product `f` with a merge `m` other than a linear one,
its inverse `i` and its unit `u`, as `hand`. -/
def handGroup (f i u : TSig.FunSym) (m : MergeForm TSig)
    (hm : (SymbolNorm.group i u (some m)).handWritten = true)
    (deps : List (TSig.FunSym × SymbolNorm TSig)) (rules : Equations TSig)
    (hst : ∀ r ∈ (SymbolNorm.group i u (some m)).equations f, r ∈ rules)
    (laws : ∀ (P : PerSymbol TSig) (E : Equations TSig), (f, .group i u (some m)) ∈ P.entries →
      (i, .inverse f u) ∈ P.entries → (∀ e ∈ deps, e ∈ P.entries) → (∀ r ∈ rules, r ∈ E) →
      (∀ r ∈ (⟨f⟩ : AC.SpineDecl TSig).equations, r ∈ E) →
      HandLaws P E f (.group i u (some m)) ∧ ∀ r ∈ rules, AgreedRule P r) : Primitive TSig where
  entries := [(f, .group i u (some m)), (i, .inverse f u)]
  deps := deps
  rules := rules
  fits P E hP hR hAC :=
    have hl := laws P E (hP _ (by simp)) (hP _ (by simp)) (fun e he => hP e (by simp [he])) hR
      (hAC (f, .group i u (some m)) (by simp) rfl)
    { recognized := fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact recognized_of_handWritten hm
        · exact ⟨some m, hP _ (by simp)⟩
      hand := fun e he hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hl.1
        · simp [SymbolNorm.handWritten] at hw
      agree := fun r hr => .inr (hl.2 r hr)
      stands := fun e he r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact .inl (hst r hr)
        · simp [SymbolNorm.equations] at hr }

/-! ## The union -/

/-- **The table of primitives** with distinct symbols. -/
def table (ps : List (Primitive TSig)) (h : ((ps.flatMap (·.entries)).map (·.1)).Nodup) :
    PerSymbol TSig :=
  ⟨ps.flatMap (·.entries), h⟩

/-- **The union theorem**: the table of primitives with distinct symbols, whose `deps` are among
its entries, has its laws for equations that are AC at its AC symbols and `rules`, each one the
table agrees on or a primitive's, among which are every primitive's. -/
theorem laws (ps : List (Primitive TSig)) (h : ((ps.flatMap (·.entries)).map (·.1)).Nodup)
    (hd : ∀ p ∈ ps, ∀ e ∈ p.deps, e ∈ ps.flatMap (·.entries)) {E rules : Equations TSig}
    (hE : ∀ e, e ∈ E ↔ e ∈ (table ps h).acSpec.equations ++ rules)
    (hrules : ∀ r ∈ rules, r ∈ tableAgreeing (table ps h) ∨ ∃ p ∈ ps, r ∈ p.rules)
    (hown : ∀ p ∈ ps, ∀ r ∈ p.rules, r ∈ rules) : Laws (table ps h) E rules := by
  have hin : ∀ {e}, e ∈ (table ps h).entries → ∃ p ∈ ps, e ∈ p.entries := List.mem_flatMap.mp
  have hfits : ∀ p ∈ ps, Fits (table ps h) E p.entries p.rules := fun p hp =>
    p.fits _ E
      (fun e he => (List.mem_append.mp he).elim (fun he => List.mem_flatMap.mpr ⟨p, hp, he⟩)
        (hd p hp e))
      (fun r hr => (hE r).mpr (List.mem_append.mpr (.inr (hown p hp r hr))))
      (fun e he hac r hr => (hE r).mpr (List.mem_append.mpr (.inl (List.mem_flatMap.mpr
        ⟨_, acDecl_of_mem (List.mem_flatMap.mpr ⟨p, hp, he⟩) hac, hr⟩))))
  refine Laws.ofShapes [] hE (fun r hr => ?_) (fun e he r hr => ?_) holds_nil (fun e he => ?_)
    (fun e he hw => ?_)
  · rcases hrules r hr with h' | ⟨p, hp, hrp⟩
    · exact .inl h'
    · rcases (hfits p hp).agree r hrp with ⟨e, he, hre⟩ | h'
      · exact .inl (mem_tableAgreeing.mpr ⟨e.1, e.2, List.mem_flatMap.mpr ⟨p, hp, he⟩, hre⟩)
      · exact .inr h'
  · obtain ⟨p, hp, he⟩ := hin he
    exact ((hfits p hp).stands e he r hr).imp (hown p hp r) (RuleHolds.mono (hown p hp))
  · obtain ⟨p, hp, he⟩ := hin he
    exact (hfits p hp).recognized e he
  · obtain ⟨p, hp, he⟩ := hin he
    exact (hfits p hp).hand e he hw

/-- **The union theorem**, for exactly the primitives' rules. -/
theorem laws_union (ps : List (Primitive TSig)) (h : ((ps.flatMap (·.entries)).map (·.1)).Nodup)
    (hd : ∀ p ∈ ps, ∀ e ∈ p.deps, e ∈ ps.flatMap (·.entries)) {E : Equations TSig}
    (hE : ∀ e, e ∈ E ↔ e ∈ (table ps h).acSpec.equations ++ ps.flatMap (·.rules)) :
    Laws (table ps h) E (ps.flatMap (·.rules)) :=
  laws ps h hd hE (fun _ hr => .inr (List.mem_flatMap.mp hr))
    fun p hp _ hr => List.mem_flatMap.mpr ⟨p, hp, hr⟩

end Primitive

/-- **The union theorem, applied** to the primitives `ps` with distinct symbols (`h`): the `deps`
among the entries, the theory's equations and the rules by `simp`, unfolding the given
definitions. -/
syntax "primitive_laws " term:max term:max " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| primitive_laws $ps $h [$defs,*]) => `(tactic|
      (refine Primitive.laws $ps $h ?_ (fun _ => ?_) ?_ ?_
       per_symbol_close [$defs,*, Primitive.table, Primitive.ofEntries, Primitive.free,
         Primitive.ac, Primitive.acUnit, Primitive.xor, Primitive.acLinear,
         Primitive.acLinearAction, Primitive.group, Primitive.groupLinear, Primitive.ring,
         Primitive.expsEntry, Primitive.action, Primitive.actionOver, Primitive.rulesAt,
         Primitive.hand, Primitive.handGroup, List.exists_mem_cons, List.exists_mem_nil]))

end Tamalean.Metatheory.Theories.PerSymbol
