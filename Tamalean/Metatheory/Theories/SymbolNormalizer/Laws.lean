module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.GroupMerge
public import Tamalean.Engine.Theory.Variants
public import Tamalean.Engine.Theory.FreshSubst

/-!
# What a theory described per symbol proves

A theory supplies its equations `E` (its `EquationalTheory`), a normalizer described per symbol
(`SymbolNormalizer`, a map from a symbol to how it is treated, read by `SymbolNormalizer.lookup`:
the order of its entries does not matter, `lookup_eq_of_perm`), its equations besides AC (`rules`),
and these facts (`LawfulSymbolNormalizer`), each with its meaning:

* the equations are, in any order, AC for the AC symbols and the rules, which mention no fresh name
  and, like AC, only the theory's symbols (`equations`, `rules_freshFree`, `inTheory`);
* per symbol (`SymbolLaws`): an AC symbol's unit is a symbol of the theory whose constant
  normalization leaves alone, with the unit law among the equations, and its merge satisfies
  `MergeLaws` on normal atoms; an AC-only symbol needs nothing beyond its AC equations; a group's
  product has its inverse and a kept unit in the table, the group's equations among the theory's,
  and its merge and the merge's negation have their laws on normal group atoms; a ring's product
  has a group as its sum, a kept unit, five distinct symbols at a ring's arities, and the ring's
  equations among the theory's; a rule at the root equals the application it rewrites, returns a
  normal form on normal arguments, and brings in no layer atom that is not one of an argument's;
  and a merge builds its results from the theory's symbols (`MergeInTheory`);
* both sides of each rule have one normal form, on normal values (`rules_agree`).

Everything else an `RTheory` and `NormalizedEquationalTheory` ask is derived
(`SymbolNormalizer.rtheory`, `NormalizedEquationalTheory.ofSymbolNormalizer`).  For a table of the
builder's primitives, so are these facts (`LawfulSymbolNormalizer.ofShapes`, in `Shapes.lean`).
This module also has the facts about `SymbolNormalizer.top` a theory's proofs read: how it treats
each symbol, by the symbol's entry.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature} (P : SymbolNormalizer TSig) (E : Equations TSig)

/-- The layer of the theory: its symbols. -/
abbrev layer (f : TSig.FunSym) : Bool := !P.isOpaque f

/-- The merge of an AC symbol with unit `u`, its results normalized without merges; without one,
no atom has a key. -/
abbrev acMerge (u : TSig.FunSym) (m : Option (MergeForm TSig)) : Merge TSig :=
  (m.map (·.toMerge P.baseTop u)).getD noKeys

/-- How a group's merge negates an atom with a key; without a merge, never. -/
abbrev groupNeg (u : TSig.FunSym) (m : Option (MergeForm TSig)) : GTerm TSig → Option (GTerm TSig) :=
  (m.map (·.neg (SymbolNorm.invOf P.lookup) P.baseTop u)).getD fun _ => none

/-- **A merge builds its results from the theory's symbols**: those of its equation's right side. -/
abbrev MergeInTheory (f u : TSig.FunSym) (m : Option (MergeForm TSig)) : Prop :=
  ∀ e ∈ m.bind (·.equation f u), patInTheory P.isOpaque e.2 = true

/-- A normal atom of the group `mult`, `inv`, `one`. -/
abbrev GroupAtom (nm : NormConstructor TSig) (mult inv one : TSig.FunSym) (v : GTerm TSig) : Prop :=
  Canon nm v ∧ DHGroup.IsGAtom mult inv one v

/-- **What a rule at the root `f` satisfies.** -/
structure RootLaws (f : TSig.FunSym) (r : List (GTerm TSig) → Option (GTerm TSig)) : Prop where
  /-- the rule's result equals the application it rewrites -/
  equal : ∀ args t, r args = some t → EquationalEq E (.func f args) t
  /-- on normal arguments, the rule returns a normal form -/
  normal : ∀ args t, (∀ a ∈ args, Canon P.top a) → r args = some t → Canon P.top t
  /-- every layer atom of the result is a layer atom of an argument -/
  layer : ∀ args t, r args = some t →
    ∀ v ∈ layerAtoms (layer P) t, ∃ a ∈ args, v ∈ layerAtoms (layer P) a

/-- **What a symbol's normalization satisfies**, by how it is treated. -/
def SymbolLaws (f : TSig.FunSym) : SymbolNorm TSig → Prop
  | .kept => True
  | .ac u m =>
      -- the unit is a symbol of the theory whose constant normalization leaves alone
      (P.top u [] = .func u [] ∧ layer P u = true) ∧
      -- the unit law is among the equations, and the merge builds from the theory's symbols
      (ACU.unitEq f u ∈ E ∧ MergeInTheory P f u m) ∧
      -- the merge has its laws on normal atoms
      MergeLaws (acMerge P u m) E f u (layer P) (CanonAtom P.top f u)
  | .acOnly => True
  | .group i u m =>
      -- its inverse and unit are the table's, its equations among the theory's, its merge builds
      -- from the theory's symbols, and it and its negation have their laws on normal group atoms
      P.lookup i = some (.inverse f u) ∧ P.lookup u = some .kept ∧
        ((∀ e ∈ SymbolNorm.groupEquations f i u, e ∈ E) ∧ MergeInTheory P f u m) ∧
        MergeLaws (acMerge P u m) E f u (layer P) (GroupAtom P.top f i u) ∧
        NegLaws (acMerge P u m) (groupNeg P u m) E f i u (layer P) (GroupAtom P.top f i u)
  | .inverse m u => ∃ mg, P.lookup m = some (.group f u mg)
  | .ring a n z o =>
      -- its sum is the table's abelian group and its unit kept, its five symbols are distinct and
      -- at a ring's arities, and its equations are among the theory's
      P.lookup a = some (.group n z none) ∧ P.lookup o = some .kept ∧ [a, n, z, f, o].Nodup ∧
        [a, n, z, f, o].map TSig.funArity = [2, 1, 0, 2, 0] ∧
        ∀ e ∈ SymbolNorm.ringEquations f a o, e ∈ E
  | .root r => RootLaws P E f (r.rewrite f)

end Tamalean.Metatheory.Theories.SymbolNormalizer

namespace Tamalean.Metatheory.Theories

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization SymbolNormalizer

variable {TSig : GTermSignature}

/-- **A lawful normalizer described per symbol**: `P` normalizes for the equations `E`, AC for
its AC symbols and `rules`, by default the equations the table stands for. -/
structure LawfulSymbolNormalizer (P : SymbolNormalizer TSig) (E : Equations TSig)
    (rules : Equations TSig := P.equations) : Prop where
  /-- the equations are, in any order, AC for the AC symbols and the rules -/
  equations : ∀ e, e ∈ E ↔ e ∈ P.acSpec.equations ++ rules
  /-- no rule mentions a fresh name -/
  rules_freshFree : Equations.freshFree rules = true
  /-- the equations mention the theory's symbols only -/
  inTheory : ∀ e ∈ E, patInTheory P.isOpaque e.1 = true ∧ patInTheory P.isOpaque e.2 = true
  /-- each symbol's normalization has the laws of its kind -/
  symbols : ∀ f k, P.lookup f = some k → SymbolLaws P E f k
  /-- both sides of each rule have one normal form, on normal values -/
  rules_agree : ∀ e ∈ rules, ∀ σ : TermValuation TSig, (∀ x, Canon P.top (σ x)) →
    norm P.top (e.1.eval σ) = norm P.top (e.2.eval σ)

end Tamalean.Metatheory.Theories

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature} {P : SymbolNormalizer TSig} {E : Equations TSig}

/-! ## How `SymbolNormalizer.top` treats a symbol -/

theorem mem_of_lookup {f : TSig.FunSym} {k : SymbolNorm TSig} (h : P.lookup f = some k) :
    (f, k) ∈ P.entries := by
  unfold SymbolNormalizer.lookup at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hf : e.1 = f := by simpa using List.find?_some he
  rw [← hf]
  exact List.mem_of_find?_eq_some he

private theorem lookup_of_mem_aux {f : TSig.FunSym} {k : SymbolNorm TSig} :
    ∀ (es : List (TSig.FunSym × SymbolNorm TSig)), (es.map (·.1)).Nodup → (f, k) ∈ es →
      ((es.find? fun e => decide (e.1 = f)).map (·.2)) = some k
  | [], _, h => by simp at h
  | e :: es, hn, h => by
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · have hne : e.1 ≠ f := fun he => hn.1 (he ▸ List.mem_map_of_mem (f := (·.1)) h)
        rw [List.find?_cons, decide_eq_false hne]
        exact lookup_of_mem_aux es hn.2 h

/-- **A symbol's entry is how `P` treats it**, the symbols being distinct. -/
theorem lookup_of_mem {f : TSig.FunSym} {k : SymbolNorm TSig} (h : (f, k) ∈ P.entries) :
    P.lookup f = some k :=
  lookup_of_mem_aux P.entries P.nodup h

/-- **The order of the entries does not matter**: tables with the same entries look up alike. -/
theorem lookup_eq_of_perm {Q : SymbolNormalizer TSig} (hp : P.entries.Perm Q.entries) :
    P.lookup = Q.lookup := by
  funext f
  cases hl : Q.lookup f with
  | some k => exact lookup_of_mem (hp.mem_iff.mpr (mem_of_lookup hl))
  | none =>
      cases hP : P.lookup f with
      | none => rfl
      | some k => cases (lookup_of_mem (P := Q) (hp.mem_iff.mp (mem_of_lookup hP))).symm.trans hl

theorem isOpaque_iff {f : TSig.FunSym} : P.isOpaque f = true ↔ P.lookup f = none := by
  unfold SymbolNormalizer.isOpaque SymbolNormalizer.lookup
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq,
    Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]

theorem isOpaque_of_mem {f : TSig.FunSym} {k : SymbolNorm TSig} (h : (f, k) ∈ P.entries) :
    P.isOpaque f = false := by
  cases hf : P.isOpaque f
  · rfl
  · cases (lookup_of_mem h).symm.trans (isOpaque_iff.mp hf)

theorem layer_of_mem {f : TSig.FunSym} {k : SymbolNorm TSig} (h : (f, k) ∈ P.entries) :
    layer P f = true := by
  simp [layer, isOpaque_of_mem h]

theorem isOpaque_of_lookup {f : TSig.FunSym} {k : SymbolNorm TSig} (h : P.lookup f = some k) :
    P.isOpaque f = false :=
  isOpaque_of_mem (mem_of_lookup h)

theorem layer_of_lookup {f : TSig.FunSym} {k : SymbolNorm TSig} (h : P.lookup f = some k) :
    layer P f = true :=
  layer_of_mem (mem_of_lookup h)

theorem lookup_of_layer {f : TSig.FunSym} (h : layer P f = true) :
    ∃ k, P.lookup f = some k := by
  cases hl : P.lookup f with
  | none => simp [layer, isOpaque_iff.mpr hl] at h
  | some k => exact ⟨k, rfl⟩

theorem baseTop_of_lookup {f : TSig.FunSym} {k : SymbolNorm TSig} (hl : P.lookup f = some k)
    (args : List (GTerm TSig)) :
    P.baseTop f args = k.withoutMerge.apply (fun _ => none) (fun g bs => .func g bs) f args := by
  unfold SymbolNormalizer.baseTop
  rw [hl]
  cases k <;> rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try rfl
  -- at an inverse: the group `baseTop` looks up has no merge, as with none
  simp only [SymbolNorm.withoutMerge, SymbolNorm.apply]
  split <;> rename_i h <;> try rfl
  obtain ⟨k', -, hk'⟩ := Option.map_eq_some_iff.mp h
  cases k' <;> cases hk'

theorem top_of_lookup {f : TSig.FunSym} {k : SymbolNorm TSig} (h : P.lookup f = some k)
    (args : List (GTerm TSig)) : P.top f args = k.apply P.lookup P.baseTop f args := by
  unfold SymbolNormalizer.top; rw [h]

theorem top_of_isOpaque {f : TSig.FunSym} (h : P.isOpaque f = true) (args : List (GTerm TSig)) :
    P.top f args = .func f args := by
  unfold SymbolNormalizer.top; rw [isOpaque_iff.mp h]

/-- At a kept symbol, `top` is `GTerm.func`. -/
theorem top_kept {f : TSig.FunSym} (h : P.lookup f = some .kept) (args : List (GTerm TSig)) :
    P.top f args = .func f args := by
  rw [top_of_lookup h]; rfl

/-- At an AC symbol, `top` is the sum. -/
theorem top_ac {f u : TSig.FunSym} {m : Option (MergeForm TSig)} (h : P.lookup f = some (.ac u m))
    (a b : GTerm TSig) : P.top f [a, b] = (acMerge P u m).sum f u a b := by
  rw [top_of_lookup h]
  cases m with
  | none => exact mulN_eq_sum a b
  | some M => rfl

/-- At an AC symbol without a merge, `top` is `mulN`. -/
theorem top_mulN {f u : TSig.FunSym} (h : P.lookup f = some (.ac u none)) (a b : GTerm TSig) :
    P.top f [a, b] = mulN f u a b := by
  rw [top_of_lookup h]; rfl

theorem top_ac_of_length {f u : TSig.FunSym} {m : Option (MergeForm TSig)}
    (h : P.lookup f = some (.ac u m)) {args : List (GTerm TSig)} (hl : args.length ≠ 2) :
    P.top f args = .func f args := by
  rw [top_of_lookup h]
  match args, hl with
  | [], _ => cases m <;> rfl
  | [_], _ => cases m <;> rfl
  | _ :: _ :: _ :: _, _ => cases m <;> rfl

/-- At an AC-only symbol, `top` is AC normalization's. -/
theorem top_acOnly {f : TSig.FunSym} (h : P.lookup f = some .acOnly) (args : List (GTerm TSig)) :
    P.top f args = AC.acTop (AC.acSpec₁ f) f args := by
  rw [top_of_lookup h]; rfl

/-- At a group's product, `top` is the group product on two arguments. -/
theorem top_group {f i u : TSig.FunSym} (h : P.lookup f = some (.group i u none))
    (a b : GTerm TSig) :
    P.top f [a, b] = Theories.DHGroup.gmul f i u a b := by
  rw [top_of_lookup h]; rfl

/-- …and with its merge. -/
theorem top_groupM {f i u : TSig.FunSym} {m : Option (MergeForm TSig)}
    (h : P.lookup f = some (.group i u m)) (a b : GTerm TSig) :
    P.top f [a, b] = (acMerge P u m).gmul (groupNeg P u m) f i u a b := by
  rw [top_of_lookup h]
  cases m with
  | none => exact (gmul_noKeys a b).symm
  | some _ => rfl

theorem top_group_of_length {f i u : TSig.FunSym} {m : Option (MergeForm TSig)}
    (h : P.lookup f = some (.group i u m)) {args : List (GTerm TSig)} (hl : args.length ≠ 2) :
    P.top f args = .func f args := by
  rw [top_of_lookup h]
  match args, hl with
  | [], _ => cases m <;> rfl
  | [_], _ => cases m <;> rfl
  | _ :: _ :: _ :: _, _ => cases m <;> rfl

/-- At a group's inverse, `top` is the group inverse on one argument. -/
theorem top_inverse {f m u : TSig.FunSym} (h : P.lookup f = some (.inverse m u))
    (hm : P.lookup m = some (.group f u none)) (a : GTerm TSig) :
    P.top f [a] = Theories.DHGroup.ginv m f u a := by
  rw [top_of_lookup h]; simp only [SymbolNorm.apply, hm]

/-- …and with its group's merge. -/
theorem top_inverseM {f m u : TSig.FunSym} {mg : Option (MergeForm TSig)}
    (h : P.lookup f = some (.inverse m u)) (hm : P.lookup m = some (.group f u mg))
    (a : GTerm TSig) :
    P.top f [a] = (acMerge P u mg).ginv (groupNeg P u mg) m f u a := by
  rw [top_of_lookup h]
  cases mg with
  | none => simp only [SymbolNorm.apply, hm]; exact (ginv_noKeys a).symm
  | some _ => simp only [SymbolNorm.apply, hm]; rfl

theorem top_inverse_of_length {f m u : TSig.FunSym} (h : P.lookup f = some (.inverse m u))
    {args : List (GTerm TSig)} (hl : args.length ≠ 1) : P.top f args = .func f args := by
  rw [top_of_lookup h]
  match args, hl with
  | [], _ => rfl
  | _ :: _ :: _, _ => rfl

/-- At a ring's product, `top` is the product of polynomials on two arguments. -/
theorem top_ring {f a n z o : TSig.FunSym} (h : P.lookup f = some (.ring a n z o))
    (x y : GTerm TSig) :
    P.top f [x, y] = Theories.DHGroup.gNF a n z (Theories.ExpRing.bagMul f o
      (Theories.DHGroup.gflat a n z x) (Theories.DHGroup.gflat a n z y)) := by
  rw [top_of_lookup h]; rfl

theorem top_ring_of_length {f a n z o : TSig.FunSym} (h : P.lookup f = some (.ring a n z o))
    {args : List (GTerm TSig)} (hl : args.length ≠ 2) : P.top f args = .func f args := by
  rw [top_of_lookup h]
  match args, hl with
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _ :: _, _ => rfl

/-- At a symbol with a rule at the root, `top` is the rule, or `GTerm.func` when it does not
apply. -/
theorem top_root {f : TSig.FunSym} {r : RootForm TSig}
    (h : P.lookup f = some (.root r)) (args : List (GTerm TSig)) :
    P.top f args = (r.rewrite f args).getD (.func f args) := by
  rw [top_of_lookup h]; rfl

/-- A kept symbol's application over canonical arguments is canonical. -/
theorem canon_kept {f : TSig.FunSym} (h : P.lookup f = some .kept) {args : List (GTerm TSig)}
    (hargs : ∀ a ∈ args, Canon P.top a) : Canon P.top (.func f args) :=
  canon_func.mpr ⟨hargs, top_kept h args⟩

/-- An application of a symbol that is not AC, to some arguments, is an atom of every AC symbol
`op`. -/
theorem isAtom_of_lookup {f op u : TSig.FunSym} {m : Option (MergeForm TSig)}
    (hop : P.lookup op = some (.ac u m)) {k : SymbolNorm TSig} (hf : P.lookup f = some k)
    (hk : k.acUnit? = none) {args : List (GTerm TSig)} (hargs : args ≠ []) :
    ACU.IsAtom op u (.func f args) := by
  refine ACU.isAtom_func (fun h => ?_) (fun h => hargs h.2)
  rw [h.1, hop] at hf; cases hf; cases hk

/-! ## An AC symbol, from its own entry -/

section AC

variable {op u : TSig.FunSym} {m : Option (MergeForm TSig)} (hop : P.lookup op = some (.ac u m))
  (hu : P.top u [] = .func u []) (hun : layer P u = true)

/-- A kept symbol is a unit's: normalization leaves its constant alone. -/
theorem unit_of_kept (h : P.lookup u = some .kept) : P.top u [] = .func u [] ∧ layer P u = true :=
  ⟨top_kept h [], layer_of_lookup h⟩

include hop in
/-- `u` is a unit of `op` on canonical terms. -/
theorem ac_unit_right (hM : MergeLaws (acMerge P u m) E op u (layer P) (CanonAtom P.top op u))
    {a : GTerm TSig} (ha : Canon P.top a) : P.top op [a, .func u []] = a := by
  rw [top_ac hop]
  exact sum_unit (top_ac hop) hM ha

include hu in
/-- Sums of canonical terms at an AC symbol without a merge are canonical. -/
theorem canon_mulN (hop : P.lookup op = some (.ac u none)) {a b : GTerm TSig}
    (ha : Canon P.top a) (hb : Canon P.top b) : Canon P.top (mulN op u a b) := by
  rw [mulN_eq_sum]
  exact canon_sum (top_ac hop) hu (noKeys_laws (E := []) (inT := layer P)) ha hb

include hun in
/-- A layer atom of a sum without a merge is one of a summand. -/
theorem layerAtoms_mulN (hop : P.lookup op = some (.ac u none)) {a b v : GTerm TSig}
    (h : v ∈ layerAtoms (layer P) (mulN op u a b)) :
    v ∈ layerAtoms (layer P) a ∨ v ∈ layerAtoms (layer P) b := by
  rw [mulN_eq_sum] at h
  exact layerAtoms_sum (layer_of_lookup hop) hun
    (noKeys_laws (E := []) (Q := fun _ => True)) h

end AC

end Tamalean.Metatheory.Theories.SymbolNormalizer
