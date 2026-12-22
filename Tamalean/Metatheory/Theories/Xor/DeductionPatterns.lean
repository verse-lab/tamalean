module

public import Tamalean.Engine.Theory.XorShapes
public import Tamalean.Metatheory.Theories.Xor.DeductionClosure
public import Tamalean.Metatheory.Proof.Checker.RedundancyPatternsSound
import Tamalean.Metatheory.Proof.Constraints.AtomDistinctSound
import Tamalean.Metatheory.Normalized.NodeNormalSound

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
  last closes "`KU(~s)` by `ku_xor`";
* **a key that cancels all of the received sum, or none of it** (`kdUnadmittedKey`, xor's own
  pattern): under `d_xor_0`, with equal summands cancelled, each summand of the sum and each of
  the key are equal or share no summand, being atoms apart by their shapes or by a negated
  equation of the context, or applications of argument-wise symbols with two arguments at one
  position apart (`termsApart`); and the key shares no summand with the sum, or the sum has none
  the key lacks.  Tamarin's normal instances of `d_xor` are the steps whose key cancels part of the
  sum and keeps part of it.  This closes the one-time pad's case where the key is the received
  sum with one more name, and the xor pair gap's where it is the sum with another pair.

A pattern stands for the normal forms of its instances, and a sum with a metavariable among its
summands may normalize to anything, so the tests read what is the same under every valuation: a
pattern's summands at the root (`psummands`), and of each summand its kind (`AtomShape`): an
application of a constructor the carrier normalizes argument-wise, a literal name or constant,
or a term the context sorts as a fresh name or a public constant.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## What the normal form of an instance of a pattern is known to be -/

end Tamalean.Metatheory.Theories.Xor

namespace Tamalean.Engine.Theories.Xor
open Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.Xor
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- What a shape says of a term. -/
@[no_expose] def AtomShape.Holds (inT : Sig.FunSym → Bool) (t : Sig.GTerm) : AtomShape Sig → Prop
  | .head f => (∃ bs, t = .func f bs) ∧ inT f = false
  | .fresh n => t = .fresh n
  | .const c => t = .const c
  | .name => t.IsFresh ∨ t.IsConst
  | .unknown => True

end Tamalean.Engine.Theories.Xor

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Summands with equal ones cancelled -/

section Cancel

variable {xr zr : Sig.FunSym} (V : Sig.GTermPattern → Sig.GTerm) (u : Sig.GTerm)

theorem xcountL_toggle (p : Sig.GTermPattern) (ps : List Sig.GTermPattern) :
    xcountL xr zr u ((toggle p ps).map V) % 2 =
      ((xflat xr zr (V p)).count u + xcountL xr zr u (ps.map V)) % 2 := by
  unfold toggle
  split
  · rename_i h
    rw [xcountL_perm ((List.perm_cons_erase (List.contains_iff_mem.mp h)).map V), List.map_cons,
      xcountL_cons]
    omega
  · rw [List.map_cons, xcountL_cons]

/-- Cancelling two equal summands keeps the parity of every summand's count. -/
theorem xcountL_keySummands (p : Sig.GTermPattern) :
    xcountL xr zr u ((keySummands xr zr p).map V) % 2 =
      xcountL xr zr u ((psummands xr zr p).map V) % 2 := by
  unfold keySummands
  induction psummands xr zr p with
  | nil => rfl
  | cons q qs ih =>
      rw [List.foldr_cons, xcountL_toggle, List.map_cons, xcountL_cons]
      omega

theorem keySummands_nodup (p : Sig.GTermPattern) : (keySummands xr zr p).Nodup := by
  unfold keySummands
  induction psummands xr zr p with
  | nil => exact List.nodup_nil
  | cons q qs ih =>
      rw [List.foldr_cons]
      unfold toggle
      split
      · exact ih.erase q
      · rename_i h
        exact List.nodup_cons.mpr ⟨fun hm => h (List.contains_iff_mem.mpr hm), ih⟩

theorem exists_of_xcountL_odd {L : List Sig.GTermPattern}
    (h : xcountL xr zr u (L.map V) % 2 = 1) : ∃ x ∈ L, u ∈ xflat xr zr (V x) := by
  refine Classical.byContradiction fun hn => ?_
  rw [xcountL_eq_zero fun z hz hu => ?_] at h
  · omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact hn ⟨x, hx, hu⟩

/-- A count with one contributor. -/
theorem xcountL_of_single {L : List Sig.GTermPattern} (hL : L.Nodup) {x : Sig.GTermPattern}
    (hx : x ∈ L) (hu : ∀ y ∈ L, y ≠ x → u ∉ xflat xr zr (V y)) :
    xcountL xr zr u (L.map V) = (xflat xr zr (V x)).count u := by
  rw [xcountL_perm ((List.perm_cons_erase hx).map V), List.map_cons, xcountL_cons,
    xcountL_eq_zero, Nat.add_zero]
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  obtain ⟨hyx, hyL⟩ := hL.mem_erase_iff.mp hy
  exact hu y hyL hyx

end Cancel

/-! ## What the tests say -/

/-- **What xor's tests on patterns read**: xor's local facts, and the model's theory symbols
`inJ`, among them xor's, off whose layer the other constructors keep their roots. -/
structure PatternLocal (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (xr zr : Sig.FunSym) (inJ : Sig.FunSym → Bool) : Prop extends Local registry xr zr where
  roots : registry.theory.OffLayerRoots inJ
  xor_in : inJ xr = true
  zero_in : inJ zr = true

namespace PatternLocal

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {xr zr : Sig.FunSym}
  {inJ : Sig.FunSym → Bool} (C : PatternLocal registry xr zr inJ) {tv : Sig.TermValuation}
  {sorted : Sig.GTermPattern → Bool}
  (hsorted : ∀ q, sorted q = true → (registry.theory.normTerm (q.eval tv)).IsFresh ∨
    (registry.theory.normTerm (q.eval tv)).IsConst)
include C hsorted

/-- What a shape says of the normal form of an instance. -/
theorem atomShape_sound (p : Sig.GTermPattern) :
    (atomShape inJ registry.theory sorted p).Holds inJ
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
    (h : (atomShape inJ registry.theory sorted p).known = true) :
    xflat xr zr (registry.theory.normTerm (p.eval tv)) =
      [registry.theory.normTerm (p.eval tv)] := by
  refine xflat_of_offLayer C.xor_in C.zero_in ?_
  have hs := C.atomShape_sound hsorted p
  generalize atomShape inJ registry.theory sorted p = s at h hs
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
    (h : (atomShape inJ registry.theory sorted p).apart
      (atomShape inJ registry.theory sorted q) = true) :
    registry.theory.normTerm (p.eval tv) ≠ registry.theory.normTerm (q.eval tv) := by
  have hp := C.atomShape_sound hsorted p
  have hq := C.atomShape_sound hsorted q
  generalize atomShape inJ registry.theory sorted p = s₁ at h hp
  generalize atomShape inJ registry.theory sorted q = s₂ at h hq
  generalize registry.theory.normTerm (p.eval tv) = u at hp ⊢
  generalize registry.theory.normTerm (q.eval tv) = w at hq ⊢
  intro heq
  subst heq
  cases s₁ <;> cases s₂ <;>
    simp only [AtomShape.apart, decide_eq_true_eq, Bool.false_eq_true] at h <;>
    simp only [AtomShape.Holds] at hp hq
  all_goals (try obtain ⟨⟨b₁, rfl⟩, -⟩ := hp)
  all_goals obtain ⟨⟨b₂, hb₂⟩, -⟩ := hq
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
    (h : atMostOne zr inJ registry.theory sorted p = true) :
    (xflat xr zr (registry.theory.normTerm (p.eval tv))).length ≤ 1 := by
  simp only [atMostOne, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | rfl
  · rw [xflat_of_offLayer C.xor_in C.zero_in (offLayerPattern_sound_of C.roots hsorted h)]
    exact Nat.le_refl _
  · rw [GTermPattern.eval_func]
    simp only [List.map_nil]
    rw [C.carrier.zero_normal, show xflat xr zr (.func zr [] : Sig.GTerm) = [] from xflat_zero]
    exact Nat.zero_le _

/-- An instance of a pattern `unadmitted` accepts is not admitted. -/
theorem unadmitted_sound {g : Sig.FunSym} {i : Nat} {p : Sig.GTermPattern}
    (h : unadmitted xr zr inJ registry.theory g i sorted p = true)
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
    (h : summandOf xr zr inJ registry.theory sorted a b = true) :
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
    have hkq : (atomShape inJ registry.theory sorted q).known = true := by
      revert hap
      cases atomShape inJ registry.theory sorted q <;> simp [AtomShape.apart,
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
    (h : cancels xr zr inJ registry.theory g sorted ps = true) :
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
    (h : cancelsTo xr zr inJ registry.theory g sorted p = true) (args : List Sig.GTerm)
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
    have hoff := offLayerPattern_sound_of C.roots hsorted h
    rw [← heq, C.carrier.zero_normal] at hoff
    simp [onLayer, C.zero_in] at hoff

section Apart

variable {neqs : List (Sig.GTermPattern × Sig.GTermPattern)}
  (hneqs : ∀ uv ∈ neqs,
    registry.theory.normTerm (uv.1.eval tv) ≠ registry.theory.normTerm (uv.2.eval tv))
include hneqs

/-- **Patterns `apartAtRoot` accepts have different instances**, under negated equations that
hold. -/
theorem apartAtRoot_sound {a b : Sig.GTermPattern}
    (h : apartAtRoot inJ registry.theory sorted neqs a b = true) :
    registry.theory.normTerm (a.eval tv) ≠ registry.theory.normTerm (b.eval tv) := by
  simp only [apartAtRoot, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | ⟨uv, huv, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · exact C.ne_of_apart hsorted h
  · rw [← h₁, ← h₂]; exact hneqs uv huv
  · exact fun he => hneqs uv huv (by rw [h₁, h₂]; exact he.symm)

mutual
/-- **Patterns `termsApart` accepts have different instances**, under negated equations that
hold: two applications of symbols normalized argument-wise are equal only with their
arguments. -/
theorem termsApart_sound : ∀ {a b : Sig.GTermPattern},
    termsApart inJ registry.theory sorted neqs a b = true →
      registry.theory.normTerm (a.eval tv) ≠ registry.theory.normTerm (b.eval tv)
  | .func f as, .func g bs, h => by
      simp only [termsApart, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨⟨hf, hg⟩, hargs⟩
      · exact C.apartAtRoot_sound hsorted hneqs h
      · rw [GTermPattern.eval_func, GTermPattern.eval_func,
          registry.theory.splitsArgs_sound (by simpa using hf),
          registry.theory.splitsArgs_sound (by simpa using hg)]
        intro he
        injection he with _ he
        exact argsApart_sound hargs (by simpa only [List.map_map, Function.comp_def] using he)
  | .metaVar _, _, h | .fresh _, _, h | .const _, _, h | .func _ _, .metaVar _, h
  | .func _ _, .fresh _, h | .func _ _, .const _, h =>
      C.apartAtRoot_sound hsorted hneqs (by simpa only [termsApart] using h)

/-- **Argument lists `argsApart` accepts have different instances' normal forms.** -/
theorem argsApart_sound : ∀ {as bs : List Sig.GTermPattern},
    argsApart inJ registry.theory sorted neqs as bs = true →
      as.map (fun a => registry.theory.normTerm (a.eval tv)) ≠
        bs.map fun b => registry.theory.normTerm (b.eval tv)
  | a :: as, b :: bs, h => by
      simp only [argsApart, Bool.or_eq_true] at h
      simp only [List.map_cons]
      rcases h with h | h
      · exact fun he => termsApart_sound h (by injection he)
      · exact fun he => argsApart_sound h (by injection he)
  | [], _, h | _ :: _, [], h => by simp [argsApart] at h
end

/-- **Patterns `summandsApart` accepts have instances that share no summand**, under negated
equations that hold. -/
theorem summandsApart_sound {a b : Sig.GTermPattern}
    (h : summandsApart inJ registry.theory sorted neqs a b = true) :
    ∀ u ∈ xflat xr zr (registry.theory.normTerm (a.eval tv)),
      u ∉ xflat xr zr (registry.theory.normTerm (b.eval tv)) := by
  simp only [summandsApart, Bool.and_eq_true] at h
  obtain ⟨⟨ha, hb⟩, hne⟩ := h
  have hne := C.termsApart_sound hsorted hneqs hne
  rw [C.xflat_of_known hsorted ha, C.xflat_of_known hsorted hb]
  intro u hu hu'
  rw [List.mem_singleton] at hu hu'
  exact hne (hu.symm.trans hu')

end Apart

omit hsorted in
/-- **A summand of an instance of a pattern is the summand of an odd number of the instances of
its summands, with equal ones cancelled** (`keySummands`). -/
theorem mem_xflat_iff (q : Sig.GTermPattern) (u : Sig.GTerm) :
    u ∈ xflat xr zr (registry.theory.normTerm (q.eval tv)) ↔
      xcountL xr zr u ((keySummands xr zr q).map fun q =>
        registry.theory.normTerm (q.eval tv)) % 2 = 1 := by
  have h₁ := C.count_psummands (tv := tv) q u
  have h₂ := xcountL_keySummands (xr := xr) (zr := zr)
    (fun q => registry.theory.normTerm (q.eval tv)) u q
  have h₃ := C.carrier.count_le_one (registry.theory.normTerm_idempotent (q.eval tv)) u
  rw [← List.count_pos_iff]
  omega

/-- **No instance of two arguments `sharedSummand` accepts is a normal sum**, under negated
equations that hold: one is `zero`, or the two share the shared summand's instance, which is a
summand of each, the only one among the summands of each, with equal ones cancelled. -/
theorem sharedSummand_sound {neqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (hneqs : ∀ uv ∈ neqs,
      registry.theory.normTerm (uv.1.eval tv) ≠ registry.theory.normTerm (uv.2.eval tv))
    {a b : Sig.GTermPattern}
    (h : sharedSummand xr zr inJ registry.theory sorted neqs a b = true) :
    xorNormal xr zr (registry.theory.normTerm (a.eval tv))
      (registry.theory.normTerm (b.eval tv)) = false := by
  rw [Bool.eq_false_iff]
  intro hn
  obtain ⟨hza, hzb, hd⟩ := xorNormal_iff.mp hn
  -- a pattern with no summand left has `zero` for its normal form
  have hnil : ∀ q : Sig.GTermPattern, keySummands xr zr q = [] →
      registry.theory.normTerm (q.eval tv) ≠ .func zr [] → False := by
    intro q hq hz
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _
      (C.carrier.xflat_ne_nil (registry.theory.normTerm_idempotent _) hz)
    have := (C.mem_xflat_iff q x).mp hx
    rw [hq] at this
    simp [xcountL] at this
  simp only [sharedSummand, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff,
    List.any_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  rcases h with (h | h) | ⟨u, hu, ⟨⟨hku, hknown⟩, hps⟩, hks⟩
  · exact hnil a h hza
  · exact hnil b h hzb
  · have hxu := C.xflat_of_known hsorted hknown
    -- the shared summand's instance is a summand of each
    have hone : ∀ q : Sig.GTermPattern, u ∈ keySummands xr zr q →
        (∀ y ∈ keySummands xr zr q,
          y = u ∨ summandsApart inJ registry.theory sorted neqs y u = true) →
        registry.theory.normTerm (u.eval tv) ∈
          xflat xr zr (registry.theory.normTerm (q.eval tv)) := by
      intro q hq hall
      refine (C.mem_xflat_iff q _).mpr ?_
      rw [xcountL_of_single _ _ (keySummands_nodup q) hq (fun y hy hyu => ?_), hxu,
        List.count_singleton_self]
      have hap := C.summandsApart_sound hsorted hneqs ((hall y hy).resolve_left hyu)
      exact fun hin => hap _ hin (by rw [hxu]; exact List.mem_singleton_self _)
    exact hd _ (hone a hu hps) (hone b hku hks)

/-- **No instance of a received sum and a key that `unadmittedKey` accepts is admitted**, under
negated equations that hold.  A summand of an instance is the summand of an odd number of the
pattern's summands' instances; across the two patterns, summands are equal or share none. -/
theorem unadmittedKey_sound {neqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (hneqs : ∀ uv ∈ neqs,
      registry.theory.normTerm (uv.1.eval tv) ≠ registry.theory.normTerm (uv.2.eval tv))
    {p k : Sig.GTermPattern}
    (h : unadmittedKey xr zr inJ registry.theory sorted neqs p k = true) :
    admitsKey xr zr (registry.theory.normTerm (p.eval tv))
      (registry.theory.normTerm (k.eval tv)) = false := by
  have hmem := C.mem_xflat_iff (tv := tv)
  simp only [unadmittedKey, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨hdec, hcase⟩ := h
  have hap : ∀ x ∈ keySummands xr zr p, ∀ y ∈ keySummands xr zr k, x ≠ y →
      ∀ u ∈ xflat xr zr (registry.theory.normTerm (x.eval tv)),
        u ∉ xflat xr zr (registry.theory.normTerm (y.eval tv)) := fun x hx y hy hxy =>
    C.summandsApart_sound hsorted hneqs ((hdec x hx y hy).resolve_left hxy)
  rw [Bool.eq_false_iff]
  intro hadm
  obtain ⟨⟨u, hu, huk⟩, w, hw, hwk⟩ := admitsKey_iff.mp hadm
  rcases hcase with hcase | hcase
  · obtain ⟨x, hx, hux⟩ := exists_of_xcountL_odd _ _ ((hmem p u).mp hu)
    obtain ⟨y, hy, huy⟩ := exists_of_xcountL_odd _ _ ((hmem k u).mp huk)
    exact hap x hx y hy (fun hxy => by simp_all) u hux huy
  · obtain ⟨x, hx, hwx⟩ := exists_of_xcountL_odd _ _ ((hmem p w).mp hw)
    refine hwk ((hmem k w).mpr ?_)
    rw [xcountL_of_single _ _ (keySummands_nodup k) (by simpa using hcase x hx)
      fun y hy hyx => hap x hx y hy (Ne.symm hyx) w hwx,
      List.count_eq_one_of_mem (C.carrier.xflat_nodup (registry.theory.normTerm_idempotent _))
        hwx]

omit hsorted in
open Tamalean.Engine.ForbiddenPattern Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.Checker Tamalean.Metatheory.ForbiddenPattern in
/-- **The forbidden pattern `kdUnadmittedKey`**: a context with a node of `d_xor_0` whose received
sum and key, read after the context's definitions, `unadmittedKey` accepts, given the terms the
context sorts and its negated equations.  A step that realizes the node reads instances of the
two, and is admitted on the traces whose steps are normal at xor's symbols.  Tamarin's normal
instances of the deconstruction of `⊕`. -/
def unadmittedKeyPattern : ForbiddenPattern registry
    (StepLocal fun st => NormalApplication (localTests xr zr) st ∧
      AdmittedDeconstruction (localTests xr zr) st) where
  name := "kdUnadmittedKey"
  check := unadmittedKeyCheck xr zr inJ registry.theory
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, -, hreal⟩ := hreal
    have hres := normTerm_eval_resolveNorm registry.theory (resolveN_sound registry.theory tv
      (ctxDefs_sound registry (Ctx.expand_holds hreal))
      ((ctxDefs registry.theory ctx.expand).length + 1))
    have hsorted : ∀ p, (((sortedTerms ctx).map fun p =>
          resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) p).contains p) = true →
        (registry.theory.normTerm (p.eval tv)).IsFresh ∨
          (registry.theory.normTerm (p.eval tv)).IsConst := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
      rw [hres q]
      exact sortedTerms_sound hreal q hq
    have hneqs : ∀ uv ∈ (negEqs ctx).map fun uv =>
          (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) uv.1,
            resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) uv.2),
        registry.theory.normTerm (uv.1.eval tv) ≠ registry.theory.normTerm (uv.2.eval tv) := by
      intro uv huv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp huv
      rw [hres, hres]
      exact negEqs_sound registry hreal w hw
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | node j n =>
        rw [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨hr, hb⟩ := hb
        obtain ⟨h, hrule, hparams⟩ := hreal _ hc
        suffices ∀ st ∈ dt, st.lawfulRule = n.rule → (∀ x ∈ n.rule.rule.params,
            registry.theory.normTerm (st.valuation x) =
              registry.theory.normTerm ((n.σ x).eval tv)) → False from
          this _ (List.getElem_mem h) hrule hparams
        intro st hst hrule hparams
        have hth : st.theory = registry.theory := by
          obtain ⟨_, hs⟩ := hv.1
          exact hs.step_theory st hst
        have hadm := (hn _ hst).2 xr 0 C.ok.xor (by rw [C.ok.arity_xor]; decide) (hrule ▸ hr)
        have hx : ∀ i < 2, (⟨i⟩ : TermMetaId) ∈ n.rule.rule.params := by
          intro i hi
          rw [hr]
          simp only [AttackerRules.kdTheoryRule, List.mem_map, List.mem_range]
          exact ⟨i, C.ok.arity_xor ▸ hi, rfl⟩
        have hkeys : ((List.range (Sig.funArity xr)).erase 0).map
            (fun k => st.theory.normTerm (st.valuation ⟨k⟩)) =
            [st.theory.normTerm (st.valuation ⟨1⟩)] := by
          rw [C.ok.arity_xor]; rfl
        rw [hkeys] at hadm
        simp only [localTests, deduction, admits, decide_true, beq_self_eq_true,
          Bool.true_and] at hadm
        rw [hth, hparams _ (hx 0 (by decide)), hparams _ (hx 1 (by decide))] at hadm
        have hfalse : admitsKey xr zr (registry.theory.normTerm ((resolveNorm registry.theory
            (ctxDefs registry.theory ctx.expand) (n.σ ⟨0⟩)).eval tv))
            (registry.theory.normTerm ((resolveNorm registry.theory
              (ctxDefs registry.theory ctx.expand) (n.σ ⟨1⟩)).eval tv)) = false :=
          C.unadmittedKey_sound hsorted hneqs hb
        rw [hres, hres, hadm] at hfalse
        cases hfalse
    | _ => simp at hb

omit hsorted in
open Tamalean.Engine.ForbiddenPattern Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.Checker Tamalean.Metatheory.ForbiddenPattern in
/-- **The forbidden pattern `kuSharedSummand`**: a context with a node of `ku_xor` whose
arguments, read after the context's definitions, `sharedSummand` accepts, given the terms the
context sorts and its negated equations.  A step that realizes the node applies `⊕` to instances
of the two, which is a normal application on the traces whose steps are normal at xor's symbols.
Tamarin's normal instances of `c_xor`, whose premises split the summands of what it concludes. -/
def sharedSummandPattern : ForbiddenPattern registry
    (StepLocal fun st => NormalApplication (localTests xr zr) st ∧
      AdmittedDeconstruction (localTests xr zr) st) where
  name := "kuSharedSummand"
  check := sharedSummandCheck xr zr inJ registry.theory
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, -, hreal⟩ := hreal
    have hres := normTerm_eval_resolveNorm registry.theory (resolveN_sound registry.theory tv
      (ctxDefs_sound registry (Ctx.expand_holds hreal))
      ((ctxDefs registry.theory ctx.expand).length + 1))
    have hsorted : ∀ p, (((sortedTerms ctx).map fun p =>
          resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) p).contains p) = true →
        (registry.theory.normTerm (p.eval tv)).IsFresh ∨
          (registry.theory.normTerm (p.eval tv)).IsConst := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
      rw [hres q]
      exact sortedTerms_sound hreal q hq
    have hneqs : ∀ uv ∈ (negEqs ctx).map fun uv =>
          (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) uv.1,
            resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) uv.2),
        registry.theory.normTerm (uv.1.eval tv) ≠ registry.theory.normTerm (uv.2.eval tv) := by
      intro uv huv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp huv
      rw [hres, hres]
      exact negEqs_sound registry hreal w hw
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | node j n =>
        rw [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨hr, hb⟩ := hb
        obtain ⟨h, hrule, hparams⟩ := hreal _ hc
        suffices ∀ st ∈ dt, st.lawfulRule = n.rule → (∀ x ∈ n.rule.rule.params,
            registry.theory.normTerm (st.valuation x) =
              registry.theory.normTerm ((n.σ x).eval tv)) → False from
          this _ (List.getElem_mem h) hrule hparams
        intro st hst hrule hparams
        have hth : st.theory = registry.theory := by
          obtain ⟨_, hs⟩ := hv.1
          exact hs.step_theory st hst
        have hnorm := (hn _ hst).1 xr C.ok.xor (hrule ▸ hr)
        have hx : ∀ i < 2, (⟨i⟩ : TermMetaId) ∈ n.rule.rule.params := by
          intro i hi
          rw [hr]
          simp only [AttackerRules.kuApplyRule, List.mem_map, List.mem_range]
          exact ⟨i, C.ok.arity_xor ▸ hi, rfl⟩
        have hargs : (constructionArgs st.valuation xr).map st.theory.normTerm =
            [st.theory.normTerm (st.valuation ⟨0⟩), st.theory.normTerm (st.valuation ⟨1⟩)] := by
          rw [constructionArgs, C.ok.arity_xor]; rfl
        rw [hargs] at hnorm
        simp only [localTests, deduction, normalApp, ↓reduceIte] at hnorm
        rw [hth, hparams _ (hx 0 (by decide)), hparams _ (hx 1 (by decide))] at hnorm
        have hfalse : xorNormal xr zr (registry.theory.normTerm ((resolveNorm registry.theory
            (ctxDefs registry.theory ctx.expand) (n.σ ⟨0⟩)).eval tv))
            (registry.theory.normTerm ((resolveNorm registry.theory
              (ctxDefs registry.theory ctx.expand) (n.σ ⟨1⟩)).eval tv)) = false :=
          C.sharedSummand_sound hsorted hneqs hb
        rw [hres, hres, hnorm] at hfalse
        cases hfalse
    | _ => simp at hb

omit hsorted in
/-- **The tests of normal deduction under xor on the patterns of a context.** -/
def patterns : NormalDeduction.PatternTests registry (localTests xr zr) where
  never := neverAdmits xr
  unadmitted := unadmitted xr zr inJ registry.theory
  cancels := cancels xr zr inJ registry.theory
  cancelsTo := cancelsTo xr zr inJ registry.theory
  never_sound {g i} h t keys := by
    simp only [neverAdmits, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at h
    exact admits_eq_false_of (by rintro ⟨h₁, h₂⟩; rcases h with h | h <;> contradiction) _ _
  unadmitted_sound hs h keys := C.unadmitted_sound hs h keys
  cancels_sound hs h := C.cancels_sound hs h
  cancelsTo_sound hs h := C.cancelsTo_sound hs h
  more := [C.unadmittedKeyPattern, C.sharedSummandPattern]

end PatternLocal

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {xr zr : Sig.FunSym}
  (C : DeductionRequirements registry xr zr)

include C in
/-- What xor's tests on patterns read, for a registry over xor. -/
theorem toPatternLocal : PatternLocal registry xr zr C.normal.inT :=
  { C.toLocal with roots := C.normal.roots, xor_in := C.ok.xor, zero_in := C.ok.zero }

/-- **The tests of normal deduction under xor on the patterns of a context.** -/
def patterns : NormalDeduction.PatternTests registry C.tests :=
  let P := (PatternLocal.patterns (C := C.toPatternLocal))
  ⟨P.never, P.unadmitted, P.cancels, P.cancelsTo, P.never_sound, P.unadmitted_sound,
    P.cancels_sound, P.cancelsTo_sound, P.more.map (·.weaken fun _ => C.agrees.normalSteps)⟩

end DeductionRequirements

end Tamalean.Metatheory.Theories.Xor
