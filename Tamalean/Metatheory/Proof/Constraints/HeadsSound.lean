module

public import Tamalean.Engine.Proof.Constraints.Heads
public import Tamalean.Metatheory.Proof.Constraints.SortedClashSound
public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theory.DestructorMatchSound

/-!
# The heads a normal form may have: the law and the proofs

The law of a carrier's table of heads (`HeadTable`, `Heads.lean`), and the soundness of the
Booleans that read it.

* `HeadTable.Open H u t`: `u` sits at an open position of `t`: on the way down to it, every
  argument is one the table opens.
* **The law at a normalizing constructor** (`HeadTable.Closed`): an application at an open
  position of `top f args` is made by `f`, or sits at an open position of an open argument.
  It holds of a constructor that rebuilds the application (`HeadTable.closed_func`), and the
  layer of a model's equations keeps it (`HeadTable.Closed.withDestructors`): a destructor
  returns a variable of a constructor pattern, which sits at an open position of an argument,
  and a ground equation returns a constant or a nullary application.
* **The law at a carrier** (`HeadTable.Law`): the same at the symbols at which the carrier is not
  argument-wise, with the normal forms of the arguments.  The free carrier has it for every
  table (`HeadTable.law_free`), the carrier of a rewrite theory when its constructor does
  (`HeadTable.Closed.law`).
* **Soundness** (`mayOpen_sound`, `mayHead_sound`): under a carrier with the law, a pattern
  whose Boolean is `false` has no instance whose normal form has the head at an open position,
  or at the root.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]

namespace HeadTable

variable (H : HeadTable TSig)

/-- **`u` sits at an open position of `t`**: no argument the table closes lies on the way down
to it. -/
inductive Open : GTerm TSig → GTerm TSig → Prop
  | refl (t : GTerm TSig) : Open t t
  | arg {u a : GTerm TSig} {f : TSig.FunSym} {args : List (GTerm TSig)} {i : Nat} :
      args[i]? = some a → H.opn f i args.length = true → Open u a → Open u (.func f args)

variable {H}

theorem Open.trans {u v t : GTerm TSig} (h₁ : H.Open u v) (h₂ : H.Open v t) : H.Open u t := by
  induction h₂ with
  | refl => exact h₁
  | arg ha ho _ ih => exact .arg ha ho ih

/-- Below an application, an open position runs through an open argument. -/
theorem open_func {u : GTerm TSig} {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h : H.Open u (.func f args)) :
    u = .func f args ∨ ∃ i a, args[i]? = some a ∧ H.opn f i args.length = true ∧ H.Open u a := by
  cases h with
  | refl => exact .inl rfl
  | arg ha ho h => exact .inr ⟨_, _, ha, ho, h⟩

/-- An atom has no application at an open position. -/
theorem not_open_fresh {g : TSig.FunSym} {bs : List (GTerm TSig)} (n : Nat) :
    ¬ H.Open (.func g bs) (.fresh n) := by
  intro h
  cases h

theorem not_open_const {g : TSig.FunSym} {bs : List (GTerm TSig)} (c : String) :
    ¬ H.Open (.func g bs) (.const c) := by
  intro h
  cases h

variable (H)

/-- **The law of a table at a normalizing constructor**: an application at an open position of
the constructor's result is made by the symbol, or sits at an open position of an open
argument. -/
def Closed (top : NormConstructor TSig) : Prop :=
  ∀ (f : TSig.FunSym) (args : List (GTerm TSig)) (g : TSig.FunSym) (bs : List (GTerm TSig)),
    H.Open (.func g bs) (top f args) →
      H.made f g = true ∨
        ∃ i a, args[i]? = some a ∧ H.opn f i args.length = true ∧ H.Open (.func g bs) a

variable {H}

/-- At a symbol whose result the constructor leaves as the application, the law asks only that
the symbol make itself. -/
theorem closed_func {f : TSig.FunSym} (hf : ∀ g, H.made f g = true ∨ g ≠ f)
    {args : List (GTerm TSig)} {g : TSig.FunSym} {bs : List (GTerm TSig)}
    (h : H.Open (.func g bs) (.func f args)) :
    H.made f g = true ∨
      ∃ i a, args[i]? = some a ∧ H.opn f i args.length = true ∧ H.Open (.func g bs) a := by
  rcases open_func h with heq | h
  · injection heq with hg
    subst hg
    exact (hf g).elim .inl fun hne => absurd rfl hne
  · exact .inr h

/-- A variable of a pattern whose symbols are all open sits at an open position of every
instance. -/
theorem open_eval_of_mem_metas {isOpaque hasRule : TSig.FunSym → Bool}
    (hopn : ∀ f, isOpaque f = true → ∀ i n, H.opn f i n = true) (τ : TermValuation TSig) :
    ∀ {p : GTermPattern TSig} {x : TermMetaId}, patConstructor isOpaque hasRule p = true →
      x ∈ p.metas → H.Open (τ x) (p.eval τ) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar y =>
      intro x _ hx
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hx
      subst hx
      exact .refl _
  | fresh n => intro x _ hx; simp at hx
  | const c => intro x _ hx; simp at hx
  | func f ps ih =>
      intro x hp hx
      simp only [patConstructor, Bool.and_eq_true] at hp
      obtain ⟨⟨hf, -⟩, hps⟩ := hp
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hx
      obtain ⟨q, hq, hxq⟩ := hx
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
      rw [GTermPattern.eval_func]
      exact .arg (by rw [List.getElem?_map, hi]; rfl) (hopn f hf _ _)
        (ih q hq (patConstructorList_iff.mp hps q hq) hxq)

/-- **The law survives the layer of a model's equations**, for a table that opens every
argument of a symbol foreign to the theory below, and by which a ground rule's head makes every
head: a destructor returns a variable of a constructor pattern its argument matched, which sits
at an open position of that argument, and a ground equation returns a public constant, or a
nullary application. -/
theorem Closed.withDestructors {R : RTheory TSig} {D : DestructorRules TSig}
    (hd : D.DisjointFrom R) (hopn : ∀ f, R.isOpaque f = true → ∀ i n, H.opn f i n = true)
    (hmade : ∀ r ∈ D.rules, GRewriteRule.publicGround r.rhs = true → ∀ g, H.made r.head g = true)
    (h : H.Closed R.top) : H.Closed (destrTop R D) := by
  intro f args g bs hu
  cases hr : D.ruleFor f with
  | none => rw [destrTop_of_none R D hr] at hu; exact h f args g bs hu
  | some r =>
      obtain ⟨hmem, rfl⟩ := D.ruleFor_some hr
      cases hm : dmatchList r.args args [] with
      | none => rw [destrTop_of_nomatch R D hr hm] at hu; exact h _ args g bs hu
      | some σ =>
          rcases D.rhs_cases hmem with ⟨x, hrhs, p, hp, hx⟩ | hg
          · rw [destrTop_of_match R D hr hm] at hu
            have hargs := dmatchList_sound hm σ (DBind.Extends.refl σ)
            rw [hrhs, GTermPattern.eval_metaVar] at hu
            obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
            refine .inr ⟨i, p.eval (DBind.toVal σ), ?_, hopn _ (hd.head_opaque r hmem) _ _,
              hu.trans (open_eval_of_mem_metas hopn _
                (patConstructorList_iff.mp (hd.args_constructor r hmem) p hp) hx)⟩
            rw [← hargs, List.getElem?_map, hi]
            rfl
          · exact .inl (hmade r hmem hg g)

/-! ## The law at a carrier -/

/-- **The law of a table at a carrier**: at a symbol at which the carrier is not argument-wise,
an application at an open position of the normal form is made by the symbol, or sits at an open
position of the normal form of an open argument. -/
def Law {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (H : HeadTable Sig.toGTermSignature) (T : GTheory Sig) :
    Prop :=
  ∀ (f : Sig.FunSym) (args : List Sig.GTerm), T.argwise f = false →
    ∀ (g : Sig.FunSym) (bs : List Sig.GTerm), H.Open (.func g bs) (T.normTerm (.func f args)) →
      H.made f g = true ∨ ∃ i a, args[i]? = some a ∧ H.opn f i args.length = true ∧
        H.Open (.func g bs) (T.normTerm a)

/-- **The free carrier has the law of every table**: it is argument-wise at every symbol. -/
theorem law_free {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (H : HeadTable Sig.toGTermSignature) :
    H.Law (GTheory.free Sig) := by
  intro f _ hf
  cases hf

/-- **The carrier of a rewrite theory has the law of its constructor.** -/
theorem Closed.law {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {H : HeadTable Sig.toGTermSignature}
    {R : RTheory Sig.toGTermSignature} (h : H.Closed R.top) : H.Law (GTheory.ofRTheory R) := by
  intro f args _ g bs hu
  change H.Open _ (norm R.top (.func f args)) at hu
  rw [norm_func] at hu
  rcases h f _ g bs hu with hm | ⟨i, a, hi, ho, ha⟩
  · exact .inl hm
  · rw [List.getElem?_map] at hi
    cases hai : args[i]? with
    | none => rw [hai] at hi; cases hi
    | some a' =>
        rw [hai] at hi
        injection hi with hi
        subst hi
        exact .inr ⟨i, a', hai, by rwa [List.length_map] at ho, ha⟩

end HeadTable

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]

/-! ## The Booleans -/

namespace Refutation.Checker
open Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  (T : GTheory Sig) (H : HeadTable Sig.toGTermSignature)

/-- `mayOpenArgsT` is `false`: no open argument may have the head at an open position. -/
theorem mayOpenArgsT_eq_false {g f : Sig.FunSym} {n : Nat} :
    ∀ {i : Nat} {args : List Sig.GTerm}, mayOpenArgsT T H g f n i args = false →
      ∀ k a, args[k]? = some a → H.opn f (i + k) n = true → mayOpenT T H g a = false
  | _, [], _, _, _, hk, _ => by simp at hk
  | i, b :: bs, h, k, a, hk, ho => by
      simp only [mayOpenArgsT, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          have ho' : H.opn f i n = true := by simpa using ho
          simpa [ho'] using h.1
      | succ k =>
          simp only [List.getElem?_cons_succ] at hk
          exact mayOpenArgsT_eq_false h.2 k a hk (by rwa [show i + 1 + k = i + (k + 1) by omega])

/-- `mayOpenArgs` is `false`: no open argument may have the head at an open position. -/
theorem mayOpenArgs_eq_false {atoms : List TermMetaId} {g f : Sig.FunSym} {n : Nat} :
    ∀ {i : Nat} {args : List Sig.GTermPattern}, mayOpenArgs T H atoms g f n i args = false →
      ∀ k p, args[k]? = some p → H.opn f (i + k) n = true → mayOpen T H atoms g p = false
  | _, [], _, _, _, hk, _ => by simp at hk
  | i, b :: bs, h, k, p, hk, ho => by
      simp only [mayOpenArgs, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          have ho' : H.opn f i n = true := by simpa using ho
          simpa [ho'] using h.1
      | succ k =>
          simp only [List.getElem?_cons_succ] at hk
          exact mayOpenArgs_eq_false h.2 k p hk (by rwa [show i + 1 + k = i + (k + 1) by omega])

variable {T H}

/-- The common step of the four proofs: an application at an open position of the normal form
of `f(args)` is `f`'s own, made by `f`, or at an open position of the normal form of an open
argument. -/
private theorem open_normTerm_func (hL : H.Law T) {f : Sig.FunSym} {args : List Sig.GTerm}
    {g : Sig.FunSym} {bs : List Sig.GTerm}
    (hu : H.Open (.func g bs) (T.normTerm (.func f args))) :
    rootHead T H f g = true ∨ ∃ i a, args[i]? = some a ∧ H.opn f i args.length = true ∧
      H.Open (.func g bs) (T.normTerm a) := by
  cases hf : T.argwise f with
  | true =>
      rw [T.argwise_sound f hf] at hu
      rcases HeadTable.open_func hu with heq | ⟨i, a, hi, ho, ha⟩
      · injection heq with hg
        subst hg
        exact .inl (by simp [rootHead, hf])
      · rw [List.getElem?_map] at hi
        cases hai : args[i]? with
        | none => rw [hai] at hi; cases hi
        | some a' =>
            rw [hai] at hi
            injection hi with hi
            subst hi
            exact .inr ⟨i, a', hai, by rwa [List.length_map] at ho, ha⟩
  | false =>
      rcases hL f args hf g bs hu with hm | h
      · exact .inl (by simp [rootHead, hf, hm])
      · exact .inr h

/-- **`mayOpenT` is sound**: when it says no, the normal form of the term has no application
of `g` at an open position. -/
theorem mayOpenT_sound (hL : H.Law T) (g : Sig.FunSym) :
    ∀ t : Sig.GTerm, mayOpenT T H g t = false →
      ∀ bs, ¬ H.Open (.func g bs) (T.normTerm t) := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro _ bs h
      rw [T.atomsFixed.1] at h
      exact HeadTable.not_open_fresh n h
  | const c =>
      intro _ bs h
      rw [T.atomsFixed.2] at h
      exact HeadTable.not_open_const c h
  | func f args ih =>
      intro hf bs hu
      simp only [mayOpenT, Bool.or_eq_false_iff] at hf
      rcases open_normTerm_func hL hu with hr | ⟨i, a, hi, ho, ha⟩
      · rw [hf.1] at hr; cases hr
      · exact ih a (List.mem_of_getElem? hi)
          (mayOpenArgsT_eq_false T H hf.2 i a hi (by simpa using ho)) bs ha

/-- **`mayHeadT` is sound**: when it says no, the normal form of the term is no application of
`g`. -/
theorem mayHeadT_sound (hL : H.Law T) (g : Sig.FunSym) :
    ∀ t : Sig.GTerm, mayHeadT T H g t = false → ∀ bs, T.normTerm t ≠ .func g bs := by
  intro t h bs heq
  have hu : H.Open (.func g bs) (T.normTerm t) := heq ▸ .refl _
  cases t with
  | metaVar e => exact e.elim
  | fresh n => rw [T.atomsFixed.1] at heq; cases heq
  | const c => rw [T.atomsFixed.2] at heq; cases heq
  | func f args =>
      cases hf : T.argwise f with
      | true =>
          rw [T.argwise_sound f hf] at heq
          injection heq with hg
          subst hg
          simp [mayHeadT, hf] at h
      | false =>
          simp only [mayHeadT, hf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at h
          rcases hL f args hf g bs hu with hm | ⟨i, a, hi, ho, ha⟩
          · rw [h.1] at hm; cases hm
          · exact mayOpenT_sound hL g a
              (mayOpenArgsT_eq_false T H h.2 i a hi (by simpa using ho)) bs ha

section Patterns

variable {atoms : List TermMetaId} {tv : Sig.TermValuation}
  (hat : ∀ m ∈ atoms, IsAtomNorm T (tv m))

include hat

/-- A metavariable that denotes an atom has no application at an open position. -/
private theorem not_open_atom {m : TermMetaId} (hm : m ∈ atoms) {g : Sig.FunSym}
    {bs : List Sig.GTerm} : ¬ H.Open (.func g bs) (T.normTerm (tv m)) := by
  intro h
  have ha := hat m hm
  cases hN : T.normTerm (tv m) with
  | metaVar e => exact e.elim
  | fresh n => rw [hN] at h; exact HeadTable.not_open_fresh n h
  | const c => rw [hN] at h; exact HeadTable.not_open_const c h
  | func f args =>
      rw [IsAtomNorm, hN] at ha
      simp [GTerm.IsFresh, GTerm.IsConst] at ha

/-- **`mayOpen` is sound**: when it says no, the normal form of no instance of the pattern has
an application of `g` at an open position. -/
theorem mayOpen_sound (hL : H.Law T) (g : Sig.FunSym) :
    ∀ p : Sig.GTermPattern, mayOpen T H atoms g p = false →
      ∀ bs, ¬ H.Open (.func g bs) (T.normTerm (p.eval tv)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro h bs
      simp only [mayOpen, Bool.not_eq_eq_eq_not, Bool.not_false,
        List.contains_iff_mem] at h
      exact not_open_atom hat h
  | fresh n =>
      intro _ bs h
      rw [GTermPattern.eval_fresh, T.atomsFixed.1] at h
      exact HeadTable.not_open_fresh n h
  | const c =>
      intro _ bs h
      rw [GTermPattern.eval_const, T.atomsFixed.2] at h
      exact HeadTable.not_open_const c h
  | func f args ih =>
      intro hf bs hu
      simp only [mayOpen, Bool.or_eq_false_iff] at hf
      rw [GTermPattern.eval_func] at hu
      rcases open_normTerm_func hL hu with hr | ⟨i, a, hi, ho, ha⟩
      · rw [hf.1] at hr; cases hr
      · rw [List.getElem?_map] at hi
        cases hpi : args[i]? with
        | none => rw [hpi] at hi; cases hi
        | some p =>
            rw [hpi] at hi
            injection hi with hi
            subst hi
            exact ih p (List.mem_of_getElem? hpi)
              (mayOpenArgs_eq_false T H hf.2 i p hpi (by simpa using ho)) bs ha

/-- **`mayHead` is sound**: when it says no, the normal form of no instance of the pattern is an
application of `g`. -/
theorem mayHead_sound (hL : H.Law T) (g : Sig.FunSym) :
    ∀ p : Sig.GTermPattern, mayHead T H atoms g p = false →
      ∀ bs, T.normTerm (p.eval tv) ≠ .func g bs := by
  intro p h bs heq
  have hu : H.Open (.func g bs) (T.normTerm (p.eval tv)) := heq ▸ .refl _
  cases p with
  | metaVar m =>
      simp only [mayHead, Bool.not_eq_eq_eq_not, Bool.not_false,
        List.contains_iff_mem] at h
      exact not_open_atom hat h hu
  | fresh n => rw [GTermPattern.eval_fresh, T.atomsFixed.1] at heq; cases heq
  | const c => rw [GTermPattern.eval_const, T.atomsFixed.2] at heq; cases heq
  | func f args =>
      rw [GTermPattern.eval_func] at heq hu
      cases hf : T.argwise f with
      | true =>
          rw [T.argwise_sound f hf] at heq
          injection heq with hg
          subst hg
          simp [mayHead, hf] at h
      | false =>
          simp only [mayHead, hf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at h
          rcases hL f _ hf g bs hu with hm | ⟨i, a, hi, ho, ha⟩
          · rw [h.1] at hm; cases hm
          · rw [List.getElem?_map] at hi
            cases hpi : args[i]? with
            | none => rw [hpi] at hi; cases hi
            | some p =>
                rw [hpi] at hi
                injection hi with hi
                subst hi
                exact mayOpen_sound hat hL g p
                  (mayOpenArgs_eq_false T H h.2 i p hpi (by simpa using ho)) bs ha

end Patterns

end Refutation.Checker

end Tamalean.Metatheory
