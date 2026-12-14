module

public import Tamalean.Engine.Search.Driver
public import Std.Data.HashMap
import Tamalean.Engine.Syntax.EnumDecEq

/-!
# The leaf, indexed

Tamarin keeps a constraint system's nodes in a map from node id to rule instance, and substitutes
its node-id equalities away (`sNodes`, `solveNodeIdEqs`), so it finds two nodes of one time
point by grouping (`enforceNodeUniqueness`, `Theory/Constraint/Solver/Simplify.hs:179-215`).  The
search reads a context as a list: it computes the classes of its slots from its time equalities as
a list (`slotClasses`), looks a slot's class up in that list (`classRep`), and finds the nodes at
a slot by a pass over the context (`nodesAt`).

This file keeps, beside a context, an index of it (`LeafIndex`):

* the classes of its slots, as a map from a slot to the least slot of its class, with each class's
  slots, merged when a time equality is added (`LeafIndex.merge`);
* the nodes at each slot, in context order;
* the terms whose `KU` it logs at each slot, in context order.

The index of a context is a fold over it from its oldest constraint (`LeafIndex.build`).  A case
of a move puts what it adds in front of the move's context (every move but a substitution), so
its index is the move's index with the new constraints inserted (`LeafIndex.after`,
`LeafIndex.after_build`).  The search carries the index from state to state
(`StateSpec.indexed`, in `Step.lean`).

**The index answers what the lists answer.**  The class of a slot in the index is its class in
`slotClasses` (`LeafIndex.cls_build`), although the list merges the equalities from the newest and
the index from the oldest: both name every slot by the least slot of its class under the closure
of the equalities (`ClassNames`, `ClassNames.unique`).  The nodes at a slot are those of
`nodesAt` (`LeafIndex.nodesAt_build`), and with the logged terms those of `SlotNodes.of`
(`LeafIndex.slotNodes_build`).
-/

public section

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The classes of the slots, whatever the order of the equalities -/

/-- **The slots `a` and `b` are one time point by the equalities `E`**: the closure of `E` under
reflexivity, symmetry and transitivity. -/
inductive SlotLinked (E : List (Nat × Nat)) : Nat → Nat → Prop
  | refl (a : Nat) : SlotLinked E a a
  | symm {a b : Nat} : SlotLinked E a b → SlotLinked E b a
  | trans {a b c : Nat} : SlotLinked E a b → SlotLinked E b c → SlotLinked E a c
  | edge {a b : Nat} : (a, b) ∈ E → SlotLinked E a b

/-- **`f` names every slot by the least slot of its class** under the equalities `E`. -/
def ClassNames (E : List (Nat × Nat)) (f : Nat → Nat) : Prop :=
  ∀ a, SlotLinked E a (f a) ∧ ∀ b, SlotLinked E a b → f a ≤ b

theorem SlotLinked.mono {E E' : List (Nat × Nat)} (h : ∀ p ∈ E, p ∈ E') {a b : Nat}
    (hl : SlotLinked E a b) : SlotLinked E' a b := by
  induction hl with
  | refl a => exact .refl a
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | edge hm => exact .edge (h _ hm)

theorem SlotLinked.of_nil {a b : Nat} (h : SlotLinked [] a b) : a = b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | edge hm => cases hm

/-- With no equality, every slot is its own class. -/
theorem classNames_nil : ClassNames [] id :=
  fun a => ⟨.refl a, fun _ h => Nat.le_of_eq h.of_nil⟩

namespace ClassNames

variable {E : List (Nat × Nat)} {f : Nat → Nat}

/-- Two slots are one time point exactly where their classes have one name. -/
theorem linked_iff (h : ClassNames E f) {a b : Nat} : SlotLinked E a b ↔ f a = f b := by
  constructor
  · intro hab
    have h₁ := (h a).2 (f b) (.trans hab (h b).1)
    have h₂ := (h b).2 (f a) (.trans (.symm hab) (h a).1)
    omega
  · intro he
    exact .trans (h a).1 (he ▸ .symm (h b).1)

/-- A class's name names itself. -/
theorem idem (h : ClassNames E f) (a : Nat) : f (f a) = f a :=
  ((h.linked_iff).mp (h a).1).symm

/-- The names are the classes' least slots, whatever the order of the equalities. -/
theorem unique {E' : List (Nat × Nat)} {g : Nat → Nat} (hf : ClassNames E f)
    (hg : ClassNames E' g) (hE : ∀ p, p ∈ E ↔ p ∈ E') (a : Nat) : f a = g a := by
  have h₁ := (hf a).2 (g a) (((hg a).1).mono fun p hp => (hE p).mpr hp)
  have h₂ := (hg a).2 (f a) (((hf a).1).mono fun p hp => (hE p).mp hp)
  omega

end ClassNames

/-- **The names after the slots `s` and `t` are identified**: the class with the larger name
joins the other. -/
def mergedNames (f : Nat → Nat) (s t : Nat) (a : Nat) : Nat :=
  if f s = f t then f a else if f a = max (f s) (f t) then min (f s) (f t) else f a

/-- **One equality more**: the names merged. -/
theorem ClassNames.cons {E : List (Nat × Nat)} {f : Nat → Nat} (h : ClassNames E f) (s t : Nat) :
    ClassNames ((s, t) :: E) (mergedNames f s t) := by
  have mono : ∀ {a b}, SlotLinked E a b → SlotLinked ((s, t) :: E) a b :=
    SlotLinked.mono fun p hp => List.mem_cons_of_mem _ hp
  have hst : SlotLinked ((s, t) :: E) s t := .edge List.mem_cons_self
  have hs := h.idem s
  have ht := h.idem t
  have las : SlotLinked E s (f s) := (h s).1
  have lat : SlotLinked E t (f t) := (h t).1
  -- through the new equality, from the class of `s` to that of `t`, and back
  have across : ∀ a b, f a = f s → f b = f t → SlotLinked ((s, t) :: E) a b := fun a b ha hb =>
    .trans (mono (h.linked_iff.mpr (ha.trans hs.symm)))
      (.trans (mono (.symm las)) (.trans hst (.trans (mono lat)
        (mono (h.linked_iff.mpr (ht.trans hb.symm))))))
  have iff : ∀ a b, SlotLinked ((s, t) :: E) a b ↔ mergedNames f s t a = mergedNames f s t b := by
    intro a b
    constructor
    · intro hab
      induction hab with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | edge hm =>
          rcases List.mem_cons.mp hm with he | he
          · cases he
            unfold mergedNames
            repeat' split
            all_goals omega
          · have := h.linked_iff.mp (.edge he)
            unfold mergedNames
            simp only [this]
    · intro he
      unfold mergedNames at he
      by_cases hc : f s = f t
      · simp only [hc, ↓reduceIte] at he
        exact mono (h.linked_iff.mpr he)
      · simp only [hc, ↓reduceIte] at he
        by_cases ha : f a = max (f s) (f t) <;> by_cases hb : f b = max (f s) (f t) <;>
          simp only [ha, hb, ↓reduceIte] at he
        · exact mono (h.linked_iff.mpr (ha.trans hb.symm))
        · rcases Nat.lt_or_gt_of_ne hc with hlt | hlt
          · exact .symm (across b a (by omega) (by omega))
          · exact across a b (by omega) (by omega)
        · rcases Nat.lt_or_gt_of_ne hc with hlt | hlt
          · exact across a b (by omega) (by omega)
          · exact .symm (across b a (by omega) (by omega))
        · exact mono (h.linked_iff.mpr he)
  intro a
  refine ⟨(iff a _).mpr ?_, fun b hb => ?_⟩
  · have hfa := h.idem a
    unfold mergedNames
    by_cases hc : f s = f t
    · simp [hc, hfa]
    · by_cases ha : f a = max (f s) (f t)
      · have hm : f (min (f s) (f t)) = min (f s) (f t) := by
          rcases Nat.le_total (f s) (f t) with hl | hl
          · rw [Nat.min_eq_left hl]; exact hs
          · rw [Nat.min_eq_right hl]; exact ht
        simp only [hc, ha, ↓reduceIte, hm]
        split <;> omega
      · simp only [hc, ha, ↓reduceIte, hfa]
  · rw [(iff a b).mp hb]
    have := (h b).2 b (.refl b)
    unfold mergedNames
    split
    · exact this
    · split <;> omega

/-- The equality of slots a constraint is, `#a = #b`. -/
def slotEqOf? : Constraint Sig → Option (Nat × Nat)
  | .formula (.atom true (.tEq s t)) => some (s.val, t.val)
  | _ => none

/-- The equalities of slots in a context, `#a = #b`, in context order. -/
def slotEqs (ctx : Ctx Sig) : List (Nat × Nat) := ctx.filterMap slotEqOf?

/-- Names for equalities with the same members are names for each other's. -/
theorem ClassNames.congr {E E' : List (Nat × Nat)} {f : Nat → Nat} (h : ClassNames E f)
    (hE : ∀ p, p ∈ E ↔ p ∈ E') : ClassNames E' f := fun a =>
  ⟨((h a).1).mono fun p hp => (hE p).mp hp,
    fun b hb => (h a).2 b (hb.mono fun p hp => (hE p).mpr hp)⟩

/-! ### The list of classes -/

/-- A slot the list of classes does not list is a class of its own. -/
def ClassListKeyed (cls : List (Nat × Nat)) : Prop :=
  ∀ a, cls.any (·.1 == a) = false → ∀ b, classRep cls b = a → b = a

theorem classRep_of_not_key {cls : List (Nat × Nat)} {a : Nat}
    (h : cls.any (·.1 == a) = false) : classRep cls a = a := by
  have : cls.find? (·.1 == a) = none := by
    rw [List.find?_eq_none]
    intro x hx hxa
    have := List.any_eq_false.mp h x hx
    simp_all
  simp [classRep, this]

theorem classRep_cons_self {cls : List (Nat × Nat)} {s : Nat} (hs : classRep cls s = s)
    (a : Nat) : classRep ((s, s) :: cls) a = classRep cls a := by
  unfold classRep
  by_cases h : s = a
  · subst h
    simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some]
    exact hs.symm
  · simp [h]

theorem classRep_map_entries {cls : List (Nat × Nat)} (h : Nat × Nat → Nat × Nat) (g : Nat → Nat)
    (hk : ∀ p, (h p).1 = p.1) (hv : ∀ p, (h p).2 = g p.2) (a : Nat) :
    classRep (cls.map h) a = if cls.any (·.1 == a) then g (classRep cls a) else a := by
  unfold classRep
  rw [List.find?_map]
  have hc : ((·.1 == a) ∘ h) = (·.1 == a) := by funext p; simp [hk]
  rw [hc]
  cases hf : cls.find? (·.1 == a) with
  | none =>
      have : cls.any (·.1 == a) = false := by
        rw [List.find?_eq_none] at hf
        simpa using fun x y hm => hf (x, y) hm
      simp [this]
  | some p =>
      have hp := List.find?_some hf
      have : cls.any (·.1 == a) = true :=
        List.any_eq_true.mpr ⟨p, List.mem_of_find?_eq_some hf, hp⟩
      simp [this, hv]

theorem classRep_addKey {cls : List (Nat × Nat)} (s r : Nat) (hr : classRep cls s = r)
    (a : Nat) :
    classRep (if cls.any (·.1 == s) then cls else (s, r) :: cls) a = classRep cls a := by
  split
  · rfl
  · rename_i h
    have hs := classRep_of_not_key (Bool.eq_false_iff.mpr h)
    rw [← hr, hs]
    exact classRep_cons_self hs a

theorem any_addKey {cls : List (Nat × Nat)} (s r a : Nat) :
    (if cls.any (·.1 == s) then cls else (s, r) :: cls).any (·.1 == a) =
      (cls.any (·.1 == a) || s == a) := by
  split
  · rename_i h
    by_cases hsa : s = a
    · subst hsa; simp [h]
    · simp [hsa]
  · simp [Bool.or_comm]

/-- **`mergeClass` merges the names.** -/
theorem classRep_mergeClass_names {cls : List (Nat × Nat)} (hk : ClassListKeyed cls) (s t a : Nat) :
    classRep (mergeClass cls s t) a = mergedNames (classRep cls) s t a := by
  unfold mergeClass mergedNames
  by_cases hc : classRep cls s = classRep cls t
  · simp [hc]
  · simp only [hc, beq_iff_eq, ↓reduceIte]
    rw [classRep_map_entries _ (fun r => if r = max (classRep cls s) (classRep cls t) then
        min (classRep cls s) (classRep cls t) else r) (fun p => by split <;> rfl)
        (fun p => by split <;> simp_all),
      any_addKey, any_addKey]
    have h1 := classRep_addKey (cls := cls) s _ rfl
    have h2 := classRep_addKey (cls := if cls.any (·.1 == s) then cls else
      (s, classRep cls s) :: cls) t (classRep cls t) (h1 t)
    simp only [h2, h1]
    by_cases ha : (cls.any (·.1 == a) || s == a || t == a) = true
    · simp only [ha, ↓reduceIte]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at ha
      obtain ⟨⟨hna, hsa⟩, hta⟩ := ha
      have hna' : cls.any (·.1 == a) = false := Bool.eq_false_iff.mpr hna
      have hfa := classRep_of_not_key hna'
      have hs : classRep cls s ≠ a := fun h => hsa (hk a hna' s h)
      have ht : classRep cls t ≠ a := fun h => hta (hk a hna' t h)
      rw [hfa]
      split <;> omega

theorem classListKeyed_mergeClass {cls : List (Nat × Nat)} (hk : ClassListKeyed cls)
    (s t : Nat) : ClassListKeyed (mergeClass cls s t) := by
  intro a ha b hb
  rw [classRep_mergeClass_names hk] at hb
  unfold mergeClass at ha
  by_cases hc : classRep cls s = classRep cls t
  · simp only [hc, beq_self_eq_true, ↓reduceIte] at ha
    simp only [mergedNames, hc, ↓reduceIte] at hb
    exact hk a ha b hb
  · simp only [hc, beq_iff_eq, ↓reduceIte] at ha
    simp only [List.any_map, Function.comp_def] at ha
    have hk1 : ∀ p : Nat × Nat, (if p.2 = max (classRep cls s) (classRep cls t) then
        (p.1, min (classRep cls s) (classRep cls t)) else (p.1, p.2)).1 = p.1 := fun p => by
      split <;> rfl
    simp only [hk1] at ha
    rw [any_addKey, any_addKey] at ha
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at ha
    obtain ⟨⟨hna, hsa⟩, hta⟩ := ha
    have hs : classRep cls s ≠ a := fun h => hsa (hk a hna s h)
    have ht : classRep cls t ≠ a := fun h => hta (hk a hna t h)
    simp only [mergedNames, hc, ↓reduceIte] at hb
    split at hb
    · omega
    · exact hk a hna b hb

/-- A fold of the slot equalities into the list of classes, from the list `cls`. -/
theorem classNames_foldl (F : List (Nat × Nat) → Constraint Sig → List (Nat × Nat))
    (hF : ∀ cls c, F cls c = match slotEqOf? c with
      | some p => mergeClass cls p.1 p.2
      | none => cls) :
    ∀ (ctx : Ctx Sig) (cls E : List (Nat × Nat)), ClassNames E (classRep cls) →
      ClassListKeyed cls →
      ClassNames (slotEqs ctx ++ E) (classRep (ctx.foldl F cls)) ∧
        ClassListKeyed (ctx.foldl F cls)
  | [], _, _, h, hk => ⟨h, hk⟩
  | c :: ctx, cls, E, h, hk => by
      rw [List.foldl_cons, hF]
      have hs : slotEqs (c :: ctx) = (slotEqOf? c).toList ++ slotEqs ctx := by
        simp only [slotEqs, List.filterMap_cons]
        cases slotEqOf? c <;> rfl
      rw [hs]
      cases hc : slotEqOf? c with
      | none => exact classNames_foldl F hF ctx cls E h hk
      | some p =>
          have hn : ClassNames (p :: E) (classRep (mergeClass cls p.1 p.2)) := by
            have e : classRep (mergeClass cls p.1 p.2) = mergedNames (classRep cls) p.1 p.2 :=
              funext (classRep_mergeClass_names hk p.1 p.2)
            rw [e]
            exact h.cons p.1 p.2
          obtain ⟨h₁, h₂⟩ :=
            classNames_foldl F hF ctx _ _ hn (classListKeyed_mergeClass hk _ _)
          refine ⟨h₁.congr fun q => ?_, h₂⟩
          simp only [List.mem_append, List.mem_cons, Option.toList_some]
          grind

/-- **The list of classes names every slot by the least slot of its class** under the context's
slot equalities. -/
theorem classNames_slotClasses (ctx : Ctx Sig) :
    ClassNames (slotEqs ctx) (classRep (slotClasses ctx)) := by
  unfold slotClasses
  rw [← List.append_nil (slotEqs ctx)]
  refine (classNames_foldl _ ?_ ctx [] [] ?_ ?_).1
  · intro cls c
    unfold slotEqOf?
    split <;> split <;> simp_all
    rename_i heq
    rw [← heq]
  · exact fun a => by simpa [classRep] using classNames_nil a
  · exact fun _ _ b hb => by simpa [classRep] using hb

/-! ## The index -/

/-- **The index of a context**: its slot classes, its nodes by slot, and the terms it logs `KU` of
by slot. -/
structure LeafIndex (Sig : GProtocolSignature) where
  /-- A slot to the least slot of its class; a slot it does not list is its own class. -/
  rep : Std.HashMap Nat Nat := {}
  /-- A class, by its least slot, to its slots; a class it does not list has its name only. -/
  members : Std.HashMap Nat (List Nat) := {}
  /-- A slot to the nodes at it, in context order. -/
  nodes : Std.HashMap Nat (List (Node Sig)) := {}
  /-- A slot to the terms whose `KU` the context logs there (`KU t @ #j`), in context order. -/
  kus : Std.HashMap Nat (List Sig.GTermPattern) := {}

namespace LeafIndex

instance : Inhabited (LeafIndex Sig) := ⟨{}⟩

/-- The class of a slot, by its least slot. -/
@[inline] def cls (x : LeafIndex Sig) (s : Nat) : Nat := x.rep.getD s s

/-- The nodes at a slot, in context order. -/
@[inline] def nodesAt (x : LeafIndex Sig) (s : TimeMetaId) : List (Node Sig) :=
  x.nodes.getD s.val []

/-- The nodes at each slot, and the terms logged `KU` of there, as the forbidden patterns read
them (`SlotNodes`). -/
@[inline] def slotNodes (x : LeafIndex Sig) : SlotNodes Sig :=
  ⟨x.nodesAt, fun j => x.kus.getD j.val []⟩

/-- **The classes after the slots `s` and `t` are identified**: the class with the larger name
joins the other, its slots renamed. -/
def merge (x : LeafIndex Sig) (s t : Nat) : LeafIndex Sig :=
  let rs := x.cls s
  let rt := x.cls t
  if rs == rt then x else
  let lo := min rs rt
  let hi := max rs rt
  let mhi := x.members.getD hi [hi]
  let mlo := x.members.getD lo [lo]
  { x with
    rep := mhi.foldl (fun r y => r.insert y lo) x.rep
    members := (x.members.erase hi).insert lo (mlo ++ mhi) }

/-- **The index with the constraint `c` added**, newer than every constraint it has. -/
def insert (c : Constraint Sig) (x : LeafIndex Sig) : LeafIndex Sig :=
  match c with
  | .formula (.atom true (.tEq s t)) => x.merge s.val t.val
  | .node s n => { x with nodes := x.nodes.insert s.val (n :: x.nodes.getD s.val []) }
  | .formula (.atom true (.action (.KU t) s)) =>
      { x with kus := x.kus.insert s.val (t :: x.kus.getD s.val []) }
  | _ => x

/-- **The index of a context**: its constraints inserted from the oldest. -/
def build (ctx : Ctx Sig) : LeafIndex Sig := ctx.foldr insert {}

/-- The new constraints of a case in front of its move's context: the index of the move's context
with them inserted is the case's. -/
theorem build_append (new ctx : Ctx Sig) : build (new ++ ctx) = new.foldr insert (build ctx) := by
  simp [build, List.foldr_append]

/-- **The index at a case** `new` of the move `r` taken at `old`, whose index is `x`: the new
constraints inserted where the case extends the move's context in front, and else the index built
again (a substitution rewrites the context).  The test compares the case's tail with the move's
context by pointer first (`scalarEq`), so that it costs no comparison where the case shares it.
`scalarEq` also answers "different" for two distinct scalars, which two lists never are: the
empty list is their only scalar. -/
def after (x : LeafIndex Sig) (old : Ctx Sig) (r : Reduction Sig) (new : Ctx Sig) :
    LeafIndex Sig :=
  match r with
  | .substitute .. => build new
  | _ =>
    let k := new.length - old.length
    if old.length ≤ new.length &&
        scalarEq (new.drop k) old (fun _ => decide (new.drop k = old)) then
      (new.take k).foldr insert x
    else build new

/-- **The index at a case is the case's index.** -/
theorem after_build (old : Ctx Sig) (r : Reduction Sig) (new : Ctx Sig) :
    after (build old) old r new = build new := by
  unfold after
  split
  · rfl
  · dsimp only
    split
    · rename_i h
      simp only [scalarEq, Bool.and_eq_true, decide_eq_true_eq] at h
      have e : new = new.take (new.length - old.length) ++ old :=
        (List.take_append_drop _ new).symm.trans (by rw [h.2])
      conv => rhs; rw [e]
      rw [build_append]
    · rfl

/-! ### The classes of the index -/

/-- Each class, by its name, lists its slots. -/
def Listed (x : LeafIndex Sig) : Prop :=
  ∀ r, x.cls r = r → ∀ y, y ∈ x.members.getD r [r] ↔ x.cls y = r

theorem getD_foldl_insert (l : List Nat) (lo : Nat) (m : Std.HashMap Nat Nat) (a : Nat) :
    (l.foldl (fun r y => r.insert y lo) m).getD a a = if a ∈ l then lo else m.getD a a := by
  induction l generalizing m with
  | nil => simp
  | cons y l ih =>
      rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
      by_cases ha : a ∈ l
      · simp [ha]
      · by_cases hy : y = a
        · subst hy; simp
        · simp [ha, hy, Ne.symm hy]

theorem merge_cls {x : LeafIndex Sig} {E : List (Nat × Nat)} (hc : ClassNames E x.cls)
    (hl : x.Listed) (s t a : Nat) : (x.merge s t).cls a = mergedNames x.cls s t a := by
  unfold merge mergedNames
  by_cases he : x.cls s = x.cls t
  · simp [he]
  · simp only [he, beq_iff_eq, ↓reduceIte]
    unfold cls
    rw [getD_foldl_insert]
    have hhi : x.cls (max (x.cls s) (x.cls t)) = max (x.cls s) (x.cls t) := by
      rcases Nat.le_total (x.cls s) (x.cls t) with h | h
      · rw [Nat.max_eq_right h]; exact hc.idem t
      · rw [Nat.max_eq_left h]; exact hc.idem s
    have := hl _ hhi a
    unfold cls at this
    simp only [this]

theorem merge_listed {x : LeafIndex Sig} {E : List (Nat × Nat)} (hc : ClassNames E x.cls)
    (hl : x.Listed) (s t : Nat) : (x.merge s t).Listed := by
  intro r hr y
  have hcls := merge_cls hc hl s t
  rw [hcls] at hr
  rw [hcls]
  by_cases he : x.cls s = x.cls t
  · have : x.merge s t = x := by simp [merge, he]
    rw [this]
    simp only [mergedNames, he, ↓reduceIte] at hr ⊢
    exact hl r hr y
  · have hm : (x.merge s t).members = (x.members.erase (max (x.cls s) (x.cls t))).insert
        (min (x.cls s) (x.cls t)) (x.members.getD (min (x.cls s) (x.cls t))
          [min (x.cls s) (x.cls t)] ++
          x.members.getD (max (x.cls s) (x.cls t)) [max (x.cls s) (x.cls t)]) := by
      simp [merge, he]
    rw [hm]
    have hs := hc.idem s
    have ht := hc.idem t
    have hlo : x.cls (min (x.cls s) (x.cls t)) = min (x.cls s) (x.cls t) := by
      rcases Nat.le_total (x.cls s) (x.cls t) with h | h
      · rw [Nat.min_eq_left h]; exact hs
      · rw [Nat.min_eq_right h]; exact ht
    have hhi : x.cls (max (x.cls s) (x.cls t)) = max (x.cls s) (x.cls t) := by
      rcases Nat.le_total (x.cls s) (x.cls t) with h | h
      · rw [Nat.max_eq_right h]; exact ht
      · rw [Nat.max_eq_left h]; exact hs
    simp only [mergedNames, he, ↓reduceIte] at hr ⊢
    rw [Std.HashMap.getD_insert, Std.HashMap.getD_erase]
    by_cases hrl : r = min (x.cls s) (x.cls t)
    · subst hrl
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_append]
      rw [hl _ hlo, hl _ hhi]
      split <;> omega
    · have hrh : r ≠ max (x.cls s) (x.cls t) := by
        intro h; rw [h] at hr; simp only [hhi, ↓reduceIte] at hr; omega
      have hr' : x.cls r = r := by
        split at hr
        · omega
        · exact hr
      simp only [beq_iff_eq, Ne.symm hrl, Ne.symm hrh, ↓reduceIte]
      rw [hl r hr' y]
      split <;> omega

/-- What the classes of the index read: the class map and the classes' slots. -/
theorem insert_classes (c : Constraint Sig) (x : LeafIndex Sig) :
    ((insert c x).rep, (insert c x).members) = match slotEqOf? c with
      | some p => ((x.merge p.1 p.2).rep, (x.merge p.1 p.2).members)
      | none => (x.rep, x.members) := by
  unfold insert slotEqOf?
  split <;> split <;> simp_all
  rename_i heq
  rw [← heq]
  exact ⟨rfl, rfl⟩

theorem cls_congr {x y : LeafIndex Sig} (h : (x.rep, x.members) = (y.rep, y.members)) :
    x.cls = y.cls := by
  simp only [Prod.mk.injEq] at h
  funext a; simp [cls, h.1]

theorem listed_congr {x y : LeafIndex Sig} (h : (x.rep, x.members) = (y.rep, y.members))
    (hy : y.Listed) : x.Listed := by
  have hc := cls_congr h
  simp only [Prod.mk.injEq] at h
  intro r hr z
  rw [hc] at hr ⊢
  rw [h.2]
  exact hy r hr z

/-- **The index of a context names its classes as the list does**: by their least slots under
its slot equalities, and lists each class's slots. -/
theorem classNames_build : ∀ ctx : Ctx Sig,
    ClassNames (slotEqs ctx) (build ctx).cls ∧ (build ctx).Listed
  | [] => ⟨fun a => by simpa [cls, build, slotEqs] using classNames_nil a,
      fun r _ y => by simp [cls, build]⟩
  | c :: ctx => by
      obtain ⟨hc, hl⟩ := classNames_build ctx
      have hb : build (c :: ctx) = insert c (build ctx) := rfl
      have hs : slotEqs (c :: ctx) = (slotEqOf? c).toList ++ slotEqs ctx := by
        simp only [slotEqs, List.filterMap_cons]
        cases slotEqOf? c <;> rfl
      have hi := insert_classes c (build ctx)
      rw [hb, hs]
      cases hp : slotEqOf? c with
      | none =>
          simp only [hp] at hi
          rw [cls_congr hi]
          exact ⟨fun a => by simpa [cls] using hc a, listed_congr hi hl⟩
      | some p =>
          simp only [hp] at hi
          rw [cls_congr hi]
          refine ⟨?_, listed_congr hi (merge_listed hc hl p.1 p.2)⟩
          have e : (build ctx |>.merge p.1 p.2).cls = mergedNames (build ctx).cls p.1 p.2 :=
            funext (merge_cls hc hl p.1 p.2)
          simp only [Option.toList_some, List.cons_append, List.nil_append]
          have := hc.cons p.1 p.2
          rw [← e] at this
          exact fun a => by simpa [cls] using this a

/-- **The class of a slot in the index of a context is its class in `slotClasses`.** -/
theorem cls_build (ctx : Ctx Sig) (a : Nat) : (build ctx).cls a = classRep (slotClasses ctx) a :=
  (classNames_build ctx).1.unique (classNames_slotClasses ctx) (fun _ => Iff.rfl) a

theorem slotEqs_cons (c : Constraint Sig) (l : Ctx Sig) :
    slotEqs (c :: l) = (slotEqOf? c).toList ++ slotEqs l := by
  simp only [slotEqs, List.filterMap_cons]
  cases slotEqOf? c <;> rfl

/-- The expansion of a constraint has its slot equality. -/
theorem slotEqs_expandOne (c : Constraint Sig) : slotEqs c.expandOne = (slotEqOf? c).toList := by
  cases c with
  | formula φ => simp only [Constraint.expandOne, slotEqs_cons]; simp [slotEqs]
  | node => rfl
  | edge => rfl
  | chain => rfl
  | termCondition => rfl
  | irreducible => rfl
  | irreducibleAC => rfl
  | last => rfl
  | solved => rfl

/-- The expansion of a context has its slot equalities. -/
theorem slotEqs_expand (ctx : Ctx Sig) : slotEqs ctx.expand = slotEqs ctx := by
  have h : ∀ l : Ctx Sig, slotEqs (l.flatMap Constraint.expandOne) = slotEqs l := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
        rw [List.flatMap_cons, slotEqs_cons, ← ih, ← slotEqs_expandOne]
        simp [slotEqs, List.filterMap_append]
  unfold Ctx.expand
  split
  · exact h ctx
  · rfl

/-- **The class of a slot in the index of a context is its class in `slotClasses` of the
context's expansion**, as the search reads it (`readCtx`). -/
theorem cls_build_expand (ctx : Ctx Sig) (a : Nat) :
    (build ctx).cls a = classRep (slotClasses ctx.expand) a :=
  (classNames_build ctx).1.unique (classNames_slotClasses ctx.expand)
    (fun p => by rw [slotEqs_expand]) a

theorem merge_nodes (x : LeafIndex Sig) (s t : Nat) : (x.merge s t).nodes = x.nodes := by
  unfold merge; dsimp only; split <;> rfl

/-- **The nodes at a slot in the index of a context are those `nodesAt` finds.** -/
theorem nodesAt_build (ctx : Ctx Sig) (s : TimeMetaId) :
    (build ctx).nodesAt s = Checker.nodesAt ctx s := by
  induction ctx with
  | nil => simp [build, LeafIndex.nodesAt, Checker.nodesAt]
  | cons c ctx ih =>
      have hb : build (c :: ctx) = insert c (build ctx) := rfl
      rw [hb]
      unfold Checker.nodesAt at ih ⊢
      rw [List.filterMap_cons, ← ih]
      cases c with
      | node s' n =>
          simp only [insert, LeafIndex.nodesAt, Std.HashMap.getD_insert]
          by_cases h : s' = s
          · subst h; simp
          · have : (s'.val == s.val) = false := by
              simp only [beq_eq_false_iff_ne]; intro e; exact h (by cases s'; cases s; simp_all)
            simp [this, h]
      | formula φ =>
          simp only [insert]
          split <;> simp_all [LeafIndex.nodesAt, merge_nodes]
      | _ => rfl

/-- **The terms logged `KU` of at a slot in the index of a context are those `SlotNodes.of`
finds.** -/
theorem kus_build (ctx : Ctx Sig) (s : TimeMetaId) :
    (build ctx).kus.getD s.val [] = (SlotNodes.of ctx).loggedKU s := by
  induction ctx with
  | nil => simp [build, SlotNodes.of]
  | cons c ctx ih =>
      have hb : build (c :: ctx) = insert c (build ctx) := rfl
      rw [hb]
      simp only [SlotNodes.of] at ih ⊢
      rw [List.filterMap_cons, ← ih]
      unfold insert
      split
      · simp [merge]
        split <;> rfl
      · rfl
      · rename_i t s'
        simp only [Std.HashMap.getD_insert]
        by_cases h : s' = s
        · subst h; simp
        · have : (s'.val == s.val) = false := by
            simp only [beq_eq_false_iff_ne]; intro e; exact h (by cases s'; cases s; simp_all)
          simp [this, h]
      · split <;> simp_all

/-- **The nodes at each slot and the logged terms in the index of a context are those
`SlotNodes.of` finds.** -/
theorem slotNodes_build (ctx : Ctx Sig) : (build ctx).slotNodes = SlotNodes.of ctx := by
  have h1 : (build ctx).nodesAt = (SlotNodes.of ctx).nodesAt := funext fun s =>
    (nodesAt_build ctx s).trans rfl
  have h2 : (fun j : TimeMetaId => (build ctx).kus.getD j.val []) = (SlotNodes.of ctx).loggedKU :=
    funext (kus_build ctx)
  simp only [slotNodes, h1, h2]

end LeafIndex

end Tamalean.Core.Refutation.Search
