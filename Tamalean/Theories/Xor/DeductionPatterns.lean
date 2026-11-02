module

public import Tamalean.Theories.Xor.DeductionClosure

/-!
# Normal deduction under xor: the tests on patterns

The forbidden patterns of normal deduction (`RedundancyDeductionCriteria.lean`) close a context
in which a step at a symbol of xor is one the criterion excludes.  They are generic in a theory's
tests on the patterns of a context (`NormalDeduction.PatternTests`); these are xor's
(`DeductionRequirements.patterns`):

* **the rules without an admitted instance** (`neverAdmits`): the deconstruction rule at the
  second argument of `⊕`, which Tamarin does not have;
* **a `KD` premise no instance of which is admitted** (`unadmitted`): under `d_xor_0`, a pattern
  whose normal forms have at most one summand (`atMostOne`: a pattern valued off the theory's
  layer, such as a name, a constant, an application of a constructor outside the theory or a term
  the context sorts; or `zero`).  A key that shares a summand with such a term cancels all of it.
  This closes a chain that would take `d_xor_0` on a received nonce;
* **a construction that cancels**, by its arguments (`cancels`): `ku_xor` with an argument
  `zero`, with two equal arguments, or with an argument that is a known atom and a summand of the
  other, whose other summands are apart from it (`apartAtoms`, by heads and sorts); and by what it
  concludes (`cancelsTo`): a normal sum has two summands at least, so `ku_xor` concludes no
  pattern of `atMostOne`, and `ku_zero` concludes `zero`, which no pattern off the layer is.  The
  last closes "`KU(~s)` by `ku_xor`".

A pattern stands for the normal forms of its instances, and a sum with a metavariable among its
summands may normalize to anything, so the tests read what is the same under every valuation: a
pattern's summands at the root (`psummands`), and of each summand its kind (`AtomShape`): an
application of a constructor the carrier normalizes argument-wise, a literal name or constant,
or a term the context sorts as a fresh name or a public constant.
-/

@[expose] public section

namespace Tamalean.Theories.Xor

open Tamalean.Core Tamalean.Core.Normalization

variable {Sig : GProtocolSignature}

/-! ## What the normal form of an instance of a pattern is known to be -/

/-- **What the normal form of every instance of a pattern is known to be, as an atom**: an
application of the argument-wise symbol `f` outside the theory, the fresh name `~n`, the
constant `'c'`, a fresh name or a public constant, or nothing. -/
inductive AtomShape (Sig : GProtocolSignature) where
  | head (f : Sig.FunSym)
  | fresh (n : Nat)
  | const (c : String)
  | name
  | unknown

section Shapes

variable (xr zr : Sig.FunSym) (inT : Sig.FunSym → Bool) (T : GTheory Sig)

/-- The shape of a pattern, with the test `sorted` of the terms a context sorts. -/
def atomShape (sorted : Sig.GTermPattern → Bool) : Sig.GTermPattern → AtomShape Sig
  | .func f args =>
      if T.argwise f && !inT f then .head f
      else if sorted (.func f args) then .name else .unknown
  | .fresh n => .fresh n
  | .const c => .const c
  | .metaVar x => if sorted (.metaVar x) then .name else .unknown

/-- **Two shapes of atoms whose terms differ**: by heads, by sorts, by names. -/
def AtomShape.apart : AtomShape Sig → AtomShape Sig → Bool
  | .head f, .head g => decide (f ≠ g)
  | .head _, .fresh _ | .head _, .const _ | .head _, .name => true
  | .fresh _, .head _ | .const _, .head _ | .name, .head _ => true
  | .fresh n, .fresh m => decide (n ≠ m)
  | .fresh _, .const _ | .const _, .fresh _ => true
  | .const c, .const d => decide (c ≠ d)
  | _, _ => false

/-- A shape that says something. -/
def AtomShape.known : AtomShape Sig → Bool
  | .unknown => false
  | _ => true

/-- What a shape says of a term. -/
@[no_expose] def AtomShape.Holds (inT : Sig.FunSym → Bool) (t : Sig.GTerm) : AtomShape Sig → Prop
  | .head f => (∃ bs, t = .func f bs) ∧ inT f = false
  | .fresh n => t = .fresh n
  | .const c => t = .const c
  | .name => t.IsFresh ∨ t.IsConst
  | .unknown => True

/-- **The summands of a pattern at the root**: the arguments of `⊕`, flattened, without `zero`. -/
def psummands : Sig.GTermPattern → List Sig.GTermPattern
  | .func f [a, b] => if f = xr then psummands a ++ psummands b else [.func f [a, b]]
  | .func f [] => if f = zr then [] else [.func f []]
  | p => [p]

/-- **No instance of the pattern has two summands or more**: it is valued off the theory's
layer, or it is `zero`. -/
def atMostOne (sorted : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) : Bool :=
  offLayerPattern inT T sorted p || decide (p = .func zr [])

/-- **The deconstruction rule of `g` at position `i` has no admitted instance**: every rule but
`d_xor_0`. -/
def neverAdmits (g : Sig.FunSym) (i : Nat) : Bool :=
  !(decide (g = xr) && i == 0)

/-- **No instance of the pattern is admitted as the `KD` premise of `d_g_i`**: under `d_xor_0`,
the pattern's instances have at most one summand. -/
def unadmitted (g : Sig.FunSym) (i : Nat) (sorted : Sig.GTermPattern → Bool)
    (p : Sig.GTermPattern) : Bool :=
  decide (g = xr) && i == 0 && atMostOne zr inT T sorted p

/-- **`a` is an atom that is a summand of `b`, once, whose other summands are apart from it.** -/
def summandOf (sorted : Sig.GTermPattern → Bool) (a b : Sig.GTermPattern) : Bool :=
  (atomShape inT T sorted a).known && (psummands xr zr b).contains a &&
    ((psummands xr zr b).erase a).all fun q =>
      (atomShape inT T sorted q).apart (atomShape inT T sorted a)

/-- **No instance of the application of `g` to the patterns is a normal application**: a sum
with `zero`, of two equal patterns, or of an atom and a sum it is a summand of. -/
def cancels (g : Sig.FunSym) (sorted : Sig.GTermPattern → Bool) (ps : List Sig.GTermPattern) :
    Bool :=
  match ps with
  | [a, b] =>
      decide (g = xr) &&
        (decide (a = .func zr []) || decide (b = .func zr []) || decide (a = b) ||
          summandOf xr zr inT T sorted a b || summandOf xr zr inT T sorted b a)
  | _ => false

/-- **No instance of the pattern is the normal form of a normal application of `g`**: a normal
sum has two summands at least, and the pattern's instances at most one; `zero` is on the
theory's layer, and the pattern's instances are not. -/
def cancelsTo (g : Sig.FunSym) (sorted : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) :
    Bool :=
  (decide (g = xr) && atMostOne zr inT T sorted p) ||
    (decide (g = zr) && offLayerPattern inT T sorted p)

end Shapes

/-! ## What the tests say -/

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} {xr zr : Sig.FunSym}
  (C : DeductionRequirements registry xr zr) {tv : Sig.TermValuation}
  {sorted : Sig.GTermPattern → Bool}
  (hsorted : ∀ q, sorted q = true → (registry.theory.normTerm (q.eval tv)).IsFresh ∨
    (registry.theory.normTerm (q.eval tv)).IsConst)
include C hsorted

/-- What a shape says of the normal form of an instance. -/
theorem atomShape_sound (p : Sig.GTermPattern) :
    (atomShape C.normal.inT registry.theory sorted p).Holds C.normal.inT
      (registry.theory.normTerm (p.eval tv)) := by
  cases p with
  | func f args =>
      simp only [atomShape]
      split_ifs with h₁ h₂
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h₁
        refine ⟨⟨(args.map (·.eval tv)).map registry.theory.normTerm, ?_⟩, h₁.2⟩
        rw [GTermPattern.eval_func]
        exact registry.theory.argwise_sound f h₁.1 _
      · exact hsorted _ h₂
      · trivial
  | fresh n => exact C.carrier.xor.fresh n
  | const c => exact C.carrier.xor.const c
  | metaVar x =>
      simp only [atomShape]
      split_ifs with h
      · exact hsorted _ h
      · trivial

/-- **The normal form of an instance of a pattern of a known shape is an atom**: off the theory's
layer, its own only summand. -/
theorem xflat_of_known {p : Sig.GTermPattern}
    (h : (atomShape C.normal.inT registry.theory sorted p).known = true) :
    xflat xr zr (registry.theory.normTerm (p.eval tv)) =
      [registry.theory.normTerm (p.eval tv)] := by
  refine C.ok.xflat_offLayer ?_
  have hs := C.atomShape_sound hsorted p
  generalize atomShape C.normal.inT registry.theory sorted p = s at h hs
  cases s with
  | head f =>
      obtain ⟨⟨bs, hb⟩, hf⟩ := hs
      rw [hb]
      exact hf
  | fresh n => rw [hs]; rfl
  | const c => rw [hs]; rfl
  | name =>
      rcases hs with hs | hs <;>
        · generalize registry.theory.normTerm (p.eval tv) = u at hs
          cases u <;> first | rfl | exact absurd hs (by simp [GTerm.IsFresh, GTerm.IsConst])
  | unknown => cases h

/-- **The instances of patterns of apart shapes differ.** -/
theorem ne_of_apart {p q : Sig.GTermPattern}
    (h : (atomShape C.normal.inT registry.theory sorted p).apart
      (atomShape C.normal.inT registry.theory sorted q) = true) :
    registry.theory.normTerm (p.eval tv) ≠ registry.theory.normTerm (q.eval tv) := by
  have hp := C.atomShape_sound hsorted p
  have hq := C.atomShape_sound hsorted q
  generalize atomShape C.normal.inT registry.theory sorted p = s₁ at h hp
  generalize atomShape C.normal.inT registry.theory sorted q = s₂ at h hq
  generalize registry.theory.normTerm (p.eval tv) = u at hp ⊢
  generalize registry.theory.normTerm (q.eval tv) = w at hq ⊢
  intro heq
  subst heq
  cases s₁ <;> cases s₂ <;>
    simp only [AtomShape.apart, decide_eq_true_eq, Bool.false_eq_true] at h <;>
    simp only [AtomShape.Holds] at hp hq
  all_goals (try obtain ⟨⟨b₁, rfl⟩, -⟩ := hp)
  all_goals (try obtain ⟨⟨b₂, hb₂⟩, -⟩ := hq)
  all_goals simp_all [GTerm.IsFresh, GTerm.IsConst]

omit hsorted in
/-- **A pattern's summands, as its instance's**: a summand's multiplicity in the normal form of
an instance is the number of its occurrences among the normal forms of the pattern's summands,
modulo 2. -/
theorem count_psummands : ∀ (p : Sig.GTermPattern) (u : Sig.GTerm),
    (xflat xr zr (registry.theory.normTerm (p.eval tv))).count u % 2 =
      xcountL xr zr u ((psummands xr zr p).map fun q => registry.theory.normTerm (q.eval tv)) % 2
  | .func f [a, b], u => by
      have ha := count_psummands a u
      have hb := count_psummands b u
      by_cases hf : f = xr
      · subst f
        rw [psummands, ite_eq_left rfl, List.map_append, xcountL_append, GTermPattern.eval_func]
        simp only [List.map_cons, List.map_nil]
        rw [C.carrier.xor.count]
        omega
      · rw [psummands, ite_eq_right hf]
        simp [xcountL]
  | .func f [], u => by
      by_cases hf : f = zr
      · subst hf
        rw [psummands, ite_eq_left rfl, GTermPattern.eval_func]
        simp only [List.map_nil]
        rw [C.carrier.zero_normal, show xflat xr f (.func f [] : Sig.GTerm) = [] from xflat_zero]
        rfl
      · rw [psummands, ite_eq_right hf]
        simp [xcountL]
  | .func f [_], u => by simp [psummands, xcountL]
  | .func f (_ :: _ :: _ :: _), u => by simp [psummands, xcountL]
  | .fresh n, u => by simp [psummands, xcountL]
  | .const c, u => by simp [psummands, xcountL]
  | .metaVar x, u => by simp [psummands, xcountL]

/-- The normal form of an instance of a pattern `atMostOne` accepts has at most one summand. -/
theorem atMostOne_sound {p : Sig.GTermPattern}
    (h : atMostOne zr C.normal.inT registry.theory sorted p = true) :
    (xflat xr zr (registry.theory.normTerm (p.eval tv))).length ≤ 1 := by
  simp only [atMostOne, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | rfl
  · rw [C.ok.xflat_offLayer (offLayerPattern_sound C.normal hsorted h)]
    exact Nat.le_refl _
  · rw [GTermPattern.eval_func]
    simp only [List.map_nil]
    rw [C.carrier.zero_normal, show xflat xr zr (.func zr [] : Sig.GTerm) = [] from xflat_zero]
    exact Nat.zero_le _

/-- An instance of a pattern `unadmitted` accepts is not admitted. -/
theorem unadmitted_sound {g : Sig.FunSym} {i : Nat} {p : Sig.GTermPattern}
    (h : unadmitted xr zr C.normal.inT registry.theory g i sorted p = true)
    (keys : List Sig.GTerm) :
    admits xr zr g i (registry.theory.normTerm (p.eval tv)) keys = false := by
  simp only [unadmitted, Bool.and_eq_true] at h
  have hlen := C.atMostOne_sound hsorted h.2
  simp only [admits, Bool.and_eq_false_iff]
  right
  split
  · exact admitsKey_of_length hlen _
  · rfl

/-- **An atom that is a summand of a sum, whose other summands are apart from it, is a summand of
its normal form.** -/
theorem summandOf_sound {a b : Sig.GTermPattern}
    (h : summandOf xr zr C.normal.inT registry.theory sorted a b = true) :
    registry.theory.normTerm (a.eval tv) ∈
        xflat xr zr (registry.theory.normTerm (a.eval tv)) ∧
      registry.theory.normTerm (a.eval tv) ∈
        xflat xr zr (registry.theory.normTerm (b.eval tv)) := by
  simp only [summandOf, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at h
  obtain ⟨⟨hk, hmem⟩, hall⟩ := h
  have hxa := C.xflat_of_known hsorted hk
  refine ⟨by rw [hxa]; exact List.mem_singleton_self _, ?_⟩
  generalize hu : registry.theory.normTerm (a.eval tv) = u at hxa
  -- the occurrences among the other summands, which are atoms apart from `a`
  have hrest : xcountL xr zr u (((psummands xr zr b).erase a).map fun q =>
      registry.theory.normTerm (q.eval tv)) = 0 := by
    refine xcountL_eq_zero fun x hx hux => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have hap := hall q hq
    have hkq : (atomShape C.normal.inT registry.theory sorted q).known = true := by
      revert hap
      cases atomShape C.normal.inT registry.theory sorted q <;> simp [AtomShape.apart,
        AtomShape.known]
    rw [C.xflat_of_known hsorted hkq, List.mem_singleton] at hux
    exact C.ne_of_apart hsorted hap (hux.symm.trans hu.symm)
  have hcount := C.count_psummands (tv := tv) b u
  have hperm := (List.perm_cons_erase hmem).map fun q => registry.theory.normTerm (q.eval tv)
  rw [xcountL_perm hperm, List.map_cons, xcountL_cons, hrest, hu, hxa] at hcount
  simp only [List.count_singleton_self, Nat.add_zero] at hcount
  rw [← List.count_pos_iff]
  omega

/-- The instances of patterns `cancels` accepts are the arguments of no normal application. -/
theorem cancels_sound {g : Sig.FunSym} {ps : List Sig.GTermPattern}
    (h : cancels xr zr C.normal.inT registry.theory g sorted ps = true) :
    normalApp xr zr g (ps.map fun p => registry.theory.normTerm (p.eval tv)) = false := by
  unfold cancels at h
  split at h
  · rename_i a b
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    simp only [List.map_cons, List.map_nil, normalApp, ↓reduceIte]
    rw [Bool.eq_false_iff]
    intro hn
    obtain ⟨hza, hzb, hd⟩ := xorNormal_iff.mp hn
    have hzero : registry.theory.normTerm ((GTermPattern.func zr []).eval tv) = .func zr [] := by
      rw [GTermPattern.eval_func]
      exact C.carrier.zero_normal
    rcases h with (((h | h) | h) | h) | h
    · rw [h] at hza; exact hza hzero
    · rw [h] at hzb; exact hzb hzero
    · subst h
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _
        (C.carrier.xflat_ne_nil (registry.theory.normTerm_idempotent _) hza)
      exact hd x hx hx
    · obtain ⟨h₁, h₂⟩ := C.summandOf_sound hsorted h
      exact hd _ h₁ h₂
    · obtain ⟨h₁, h₂⟩ := C.summandOf_sound hsorted h
      exact hd _ h₂ h₁
  · cases h

/-- No instance of a pattern `cancelsTo` accepts is the normal form of a normal application. -/
theorem cancelsTo_sound {g : Sig.FunSym} {p : Sig.GTermPattern}
    (h : cancelsTo xr zr C.normal.inT registry.theory g sorted p = true) (args : List Sig.GTerm)
    (hlen : args.length = Sig.funArity g) (hargs : ∀ a ∈ args, registry.theory.normTerm a = a)
    (hn : normalApp xr zr g args = true) :
    registry.theory.normTerm (.func g args) ≠ registry.theory.normTerm (p.eval tv) := by
  intro heq
  simp only [cancelsTo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [C.ok.arity_xor] at hlen
    match args, hlen with
    | [a, b], _ =>
        have hn' : xorNormal g zr a b = true := by simpa [normalApp] using hn
        obtain ⟨hza, hzb, hd⟩ := xorNormal_iff.mp hn'
        have hle := C.atMostOne_sound hsorted h
        rw [← heq, (C.carrier.xflat_xor_perm (hargs a (by simp)) (hargs b (by simp)) hd).length_eq,
          List.length_append] at hle
        have h₁ := List.length_pos_iff.mpr (C.carrier.xflat_ne_nil (hargs a (by simp)) hza)
        have h₂ := List.length_pos_iff.mpr (C.carrier.xflat_ne_nil (hargs b (by simp)) hzb)
        omega
  · rw [C.ok.arity_zero] at hlen
    obtain rfl := List.length_eq_zero_iff.mp hlen
    have hoff := offLayerPattern_sound C.normal hsorted h
    rw [← heq, C.carrier.zero_normal] at hoff
    simp [onLayer, C.ok.zero] at hoff

omit hsorted in
/-- **The tests of normal deduction under xor on the patterns of a context.** -/
def patterns : NormalDeduction.PatternTests registry C.tests where
  never := neverAdmits xr
  unadmitted := unadmitted xr zr C.normal.inT registry.theory
  cancels := cancels xr zr C.normal.inT registry.theory
  cancelsTo := cancelsTo xr zr C.normal.inT registry.theory
  never_sound {g i} h t keys := by
    simp only [neverAdmits, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at h
    exact admits_eq_false_of (by rintro ⟨h₁, h₂⟩; rcases h with h | h <;> contradiction) _ _
  unadmitted_sound hs h keys := C.unadmitted_sound hs h keys
  cancels_sound hs h := C.cancels_sound hs h
  cancelsTo_sound hs h := C.cancelsTo_sound hs h

end DeductionRequirements

end Tamalean.Theories.Xor
