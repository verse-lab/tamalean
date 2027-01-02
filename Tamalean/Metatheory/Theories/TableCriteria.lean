module

public import Tamalean.Metatheory.Theories.TheoryCriteria
public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Metatheory.Theories.NonCancelling
public import Tamalean.Metatheory.Theories.Exempt
public import Tamalean.Metatheory.Theories.Extracting
public import Tamalean.Metatheory.Theories.Xor.Slice
public import Tamalean.Metatheory.Theories.Group.Slice
public import Tamalean.Metatheory.Theories.Group.MergedSlice
public import Tamalean.Metatheory.Theories.DHModule.Slice
public import Tamalean.Metatheory.Theories.ExtractingOver
public import Tamalean.Metatheory.Theories.SymbolNormalizer.OverParts
public import Tamalean.Metatheory.Proof.Checker.RedundancyStack

/-!
# The criteria a table's theories enable

A theory whose normalizer is a table states the criteria it enables through the table's parts
(`TablePart`): each part gets the slice of the check it passes (non-cancelling, cancelling, group,
extracting, a group whose atoms merge) or the exempt slice, and the model the slices' union
(`Slice.union`).  With no exempt part the union has an order closure, and the model gets all of
the built-in criteria; otherwise those up to the commutative criterion.  The parts are the
theory's, proved once (`TableParts`) and renamed into the model's symbols (`Parts`).  Every other
check is decided by the kernel at the model (`okB`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.TableCriteria
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.SymbolNormalizer

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {T : Theory}
  {Symbols : GTermSignature → Type} [NormalizedEquationalTheory Symbols] [TheoryImpl T Symbols]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}

/-- **A model's table parts**, with their checks; `keeps`, where the theory proves once that every
entry keeps every closed property. -/
structure Parts (S : Symbols Sig.toGTermSignature) where
  parts : List (TablePart Sig.toGTermSignature)
  ok : ∀ p ∈ parts, p.okB (NormalizedEquationalTheory.table S) = true
  keeps : Bool := false
  keeps_ok : keeps = true → keepsB (NormalizedEquationalTheory.table S) = true := by
    intro h; cases h

/-- **The theory's parts, proved once**, renamed into the model's symbols. -/
def Parts.ofTheory [TableParts T] (M : OverTheory T registry S) : Parts S where
  parts := (TableParts.parts (T := T)).map (TablePart.rename M.embedding.fn)
  ok := TableParts.okOf M.embedding (by rw [M.symbols]) rfl
  keeps := TableParts.keeps (T := T)
  keeps_ok h := TableParts.keepsOf M.embedding (by rw [M.symbols]) h

variable (M : OverTheory T registry S)

/-- A table that is one theory whose entries are no primitives of it. -/
def Parts.whole (Q : Parts S) : Bool :=
  match Q.parts with
  | [⟨_, none⟩] | [⟨_, some (.merged ..)⟩] => true
  | _ => false

theorem tableCarrier (M : OverTheory T registry S) :
    TableCarrier registry.theory (NormalizedEquationalTheory.table S) :=
  M.carrier ▸ NormalizedEquationalTheory.tableCarrier S M.layer M.disjoint

/-- **The other constructors keep their roots off the symbols `inJ`**: argument-wise at every
other constructor, or opaque with ground rules where the layer has ground equations. -/
def rootsB (inJ : Sig.FunSym → Bool) : Bool :=
  Sig.funSymbols.all (fun g => Sig.isDestructor g || inJ g || registry.theory.argwise g) ||
  Sig.funSymbols.all (fun g =>
    (Sig.isDestructor g || inJ g ||
      ((NormalizedEquationalTheory.rtheory S).isOpaque g &&
        (M.layer.ruleFor g).all fun r => GRewriteRule.publicGround r.rhs)) &&
    (!(NormalizedEquationalTheory.rtheory S).isOpaque g || !inJ g))

theorem roots {inJ : Sig.FunSym → Bool} (h : rootsB M inJ = true) :
    registry.theory.OffLayerRoots inJ := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact GTheory.offLayerRoots_of_argwise _ _ h
  · exact M.carrier ▸ RTheory.withDestructors_offLayerRoots _ M.layer _ M.disjoint inJ h

/-- The table's layer, as the engine's test.  Where the search is given such a test, the slices
write out `inLayer` of a table: a closure of the engine's function, which runs natively, rather
than of this file's. -/
abbrev inTable : Sig.FunSym → Bool :=
  Engine.SymbolNormalizer.inLayer (NormalizedEquationalTheory.table S)

/-- A part's layer, as the engine's test. -/
abbrev inPart (p : TablePart Sig.toGTermSignature) : Sig.FunSym → Bool :=
  Engine.SymbolNormalizer.inLayer (restrict (NormalizedEquationalTheory.table S) p.sel)

/-- The symbols of a part's layer-atom law: the part's layer, or the table's for a whole table. -/
def lawSymbols (whole : Bool) (p : TablePart Sig.toGTermSignature) : Sig.FunSym → Bool :=
  if whole then layer (NormalizedEquationalTheory.table S)
  else layer (restrict (NormalizedEquationalTheory.table S) p.sel)

/-- The exempt slice's table: the part's, or the table for a whole table. -/
def exemptTable (whole : Bool) (p : TablePart Sig.toGTermSignature) :
    Engine.SymbolNormalizer Sig.toGTermSignature :=
  if whole then NormalizedEquationalTheory.table S
  else restrict (NormalizedEquationalTheory.table S) p.sel

/-- The exempt slice's symbols: its table's layer. -/
abbrev exemptSymbols (whole : Bool) (p : TablePart Sig.toGTermSignature) : Sig.FunSym → Bool :=
  Engine.SymbolNormalizer.inLayer (exemptTable (S := S) whole p)

/-! ## A group whose atoms merge -/

/-- **A table's group whose atoms merge**, as its part's kind states it (`PartKind.merged`):
the group at `op`, `i`, `u` whose atoms `C` (arity `n`, position `j`) merge over the group at `h`,
`hi`, `e`, the rule over it at `over` where it has one, and the part's symbols `syms`. -/
structure Merge (Sig : GProtocolSignature) where
  op : Sig.FunSym
  i : Sig.FunSym
  u : Sig.FunSym
  C : Sig.FunSym
  h : Sig.FunSym
  hi : Sig.FunSym
  e : Sig.FunSym
  n : Nat
  j : Nat
  over : Option Sig.FunSym
  syms : List Sig.FunSym

namespace Merge

variable (m : Merge Sig)

/-- The part's other symbols (`mergedRest`). -/
abbrev rest : List Sig.FunSym := mergedRest m.syms m.op m.i m.u m.C m.h m.hi m.e m.over

/-- **The check the part's kind passes**, once with the theory (`TablePart.merged`). -/
abbrev okB (P : SymbolNormalizer Sig.toGTermSignature) : Bool :=
  mergedOkB P m.syms m.op m.i m.u m.C m.h m.hi m.e m.n m.j m.over

/-- The other symbols, as a selector. -/
abbrev restSel : Sig.FunSym → Bool := fun f => m.rest.contains f

/-- The other symbols' layer. -/
abbrev keys (S : Symbols Sig.toGTermSignature) : Sig.FunSym → Bool :=
  Engine.SymbolNormalizer.inLayer (restrict (NormalizedEquationalTheory.table S) m.restSel)

/-- The tests below the merged group: the lower group's, with the other symbols' if any. -/
def belowTests (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) : TheoryDeduction Sig :=
  if m.rest.isEmpty then Engine.Theories.Group.deduction m.h m.hi m.e
  else (Engine.Theories.Group.deduction m.h m.hi m.e).union
    (NonCancelling.deduction registry.theory (m.keys S))

/-- The merged group's tests over those below. -/
def baseTests (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) : TheoryDeduction Sig :=
  (m.belowTests registry S).union
    (Engine.Theories.Group.deductionM m.op m.i m.u m.C m.n m.j m.h m.hi m.e)

/-- The part's tests: the merged group's, with the rule's over them where one is. -/
def tests (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) : TheoryDeduction Sig :=
  match m.over with
  | some d => (m.baseTests registry S).union (Extracting.atTests registry.theory d)
  | none => m.baseTests registry S

end Merge

/-- **What the merged group's slices ask of the model beyond the part's check**: the rules'
normal construction at the lower group, the other symbols, the merged group and the rule over them,
the tests' disjointness, the rule's place over the slices below, and that the constructors outside
the table stay off its symbols.  Another theory's may land on the group's: `(c₁ + c₂) ⊕ 0`. -/
def mergeB (m : Merge Sig) : Bool :=
  let disj (a b : Sig.FunSym → Bool) := Sig.funSymbols.all fun f => !(a f && b f)
  NormalConstruction.okB registry (Engine.Theories.Group.groupSymbols m.h m.hi m.e) &&
    (m.rest.isEmpty ||
      NormalConstruction.okB registry (m.keys S) &&
        disj (Engine.Theories.Group.deduction (Sig := Sig) m.h m.hi m.e).inT
          (NonCancelling.deduction registry.theory (m.keys S)).inT) &&
    NormalConstruction.okB registry (Engine.Theories.Group.mergedSymbols m.op m.i m.u m.C) &&
    disj (m.belowTests registry S).inT
      (Engine.Theories.Group.deductionM (Sig := Sig) m.op m.i m.u m.C m.n m.j m.h m.hi m.e).inT &&
    match m.over with
    | some d =>
        belowOkB (m.belowTests registry S) m.op m.i m.u m.C d m.h m.hi m.e &&
        !Sig.isDestructor d && NormalConstruction.okB registry (m.tests registry S).inT &&
        rootsB M (inTable (S := S))
    | none => true

/-- What the part's check gives the slices. -/
theorem Merge.facts {m : Merge Sig} {P : SymbolNormalizer Sig.toGTermSignature}
    (ht : m.okB P = true) :
    mergedAtB P m.op m.i m.u m.C m.n m.j m.h m.hi m.e = true ∧ P.groupAtB m.h m.hi m.e = true ∧
    partOkB P m.restSel = true ∧ nonCancellingB (restrict P m.restSel) = true ∧
    Sig.funArity m.h = 2 ∧ Sig.funArity m.hi = 1 ∧ Sig.funArity m.e = 0 ∧
    Sig.funArity m.op = 2 ∧ Sig.funArity m.i = 1 ∧ Sig.funArity m.u = 0 ∧
    Sig.funArity m.C = m.n ∧ m.C ≠ m.op ∧ m.C ≠ m.i ∧ m.C ≠ m.u := by
  simp only [Merge.okB, mergedOkB, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hp⟩, hn⟩, h2⟩, hi1⟩, e0⟩, op2⟩, i1⟩, u0⟩, Cn⟩, Co⟩, Ci⟩, Cu⟩, -⟩ := ht
  have hg : P.groupAtB m.h m.hi m.e = true := by
    simp only [mergedAtB, Bool.and_eq_true] at hm; exact hm.1.2
  exact ⟨hm, hg, hp, hn, h2, hi1, e0, op2, i1, u0, Cn, Co, Ci, Cu⟩

theorem Merge.overAt {m : Merge Sig} {P : SymbolNormalizer Sig.toGTermSignature}
    (ht : m.okB P = true) {d : Sig.FunSym} (ho : m.over = some d)
    {ps qs qs' : List (GTermPattern Sig.toGTermSignature)} {x : TermMetaId}
    (hr : ruleAt P d m.C m.u m.e = some (ps, qs, qs', x)) :
    overAtB P d m.C m.u m.e ps qs qs' x m.op m.i m.n m.j m.h m.hi = true := by
  simp only [Merge.okB, mergedOkB, ho, hr, Bool.and_eq_true] at ht
  exact ht.2

theorem Merge.okB_none {m : Merge Sig} {P : SymbolNormalizer Sig.toGTermSignature}
    {d : Sig.FunSym} (ho : m.over = some d) (hr : ruleAt P d m.C m.u m.e = none) :
    m.okB P = false := by
  simp [Merge.okB, mergedOkB, ho, hr]

/-- The merged group's tests are at symbols of the table: the part's check looks each up. -/
theorem Merge.tests_inTable {m : Merge Sig}
    (ht : m.okB (NormalizedEquationalTheory.table S) = true) (g : Sig.FunSym)
    (hg : (m.tests registry S).inT g = true) : inTable (S := S) g = true := by
  have hm := mergedAt_of_check (Merge.facts ht).1
  have hl := groupAt_of_check (Merge.facts ht).2.1
  have hL {f k} : (NormalizedEquationalTheory.table S).lookup f = some k →
      inTable (S := S) f = true := layer_of_lookup
  have hk (h : m.keys S g = true) : inTable (S := S) g = true :=
    have ⟨_, h⟩ := lookup_of_layer h
    layer_of_mem (mem_restrict.mp (mem_of_lookup h)).1
  have hd d (ho : m.over = some d) : inTable (S := S) d = true := by
    cases hr : ruleAt (NormalizedEquationalTheory.table S) d m.C m.u m.e with
    | none => simp [Merge.okB_none ho hr] at ht
    | some _ => exact hL (ruleAt_iff.mp hr)
  unfold Merge.tests Merge.baseTests Merge.belowTests at hg
  split at hg <;> split at hg <;>
    simp [TheoryDeduction.union, TheoryDeduction.unionInT, Engine.Theories.Group.deduction,
      Engine.Theories.Group.deductionM, Engine.Theories.Group.mergedSymbols,
      Engine.Theories.Group.groupSymbols, NonCancelling.deduction, Extracting.atTests,
      symbolIs] at hg <;> grind only

variable (heads : List (TransparentHead registry))

/-- **The slices below the merged group**, with their closure on any run: the lower group's, with
the other symbols' where there are some. -/
def belowSlice (m : Merge Sig) (ht : m.okB (NormalizedEquationalTheory.table S) = true)
    (h : mergeB M m = true) :
    {B : (B : Slice registry heads) × RunClosure registry B.tests heads //
      B.1.tests = m.belowTests registry S ∧ B.1.order.isSome = true} :=
  have hf := Merge.facts ht
  have hl : Group.PlainLocal registry m.h m.hi m.e :=
    .ofCheck (M.carrier ▸ NormalizedEquationalTheory.groupCarrier S M.layer M.disjoint hf.2.1)
      (by simp only [mergeB, Bool.and_eq_true] at h; exact h.1.1.1.1) M.normal.split
      hf.2.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.1
  let low := Group.slice hl heads
  if hr : m.rest.isEmpty = true then
    ⟨⟨low, hl.runClosure heads⟩, by simp [Merge.belowTests, hr, low, Group.slice], rfl⟩
  else
    have hk : partOkB (NormalizedEquationalTheory.table S) m.restSel = true ∧
        nonCancellingB (restrict (NormalizedEquationalTheory.table S) m.restSel) = true ∧
        NormalConstruction.okB registry (m.keys S) = true ∧
        (Sig.funSymbols.all fun f =>
          !((Engine.Theories.Group.deduction (Sig := Sig) m.h m.hi m.e).inT f &&
          (NonCancelling.deduction registry.theory (m.keys S)).inT f)) = true := by
      simp only [mergeB, hr, Bool.false_or, Bool.and_eq_true] at h
      exact ⟨hf.2.2.1, hf.2.2.2.1, h.1.1.1.2.1, h.1.1.1.2.2⟩
    have off := (tableCarrier M).partOffLayer m.restSel hk.1 hk.2.1
    let keys := NonCancelling.slice (m.keys S) hk.2.2.1 M.normal.split off heads
    have hd := disjoint_of_check hk.2.2.2
    ⟨⟨low.union keys hd, low.unionRun keys hd (hl.runClosure heads)
        (NonCancelling.checkedRunClosure (m.keys S) hk.2.2.1 M.normal.split off heads)⟩,
      by simp [Merge.belowTests, hr, low, keys, Group.slice, NonCancelling.slice, Slice.union],
      rfl⟩

theorem mergeB_cipher {m : Merge Sig} (ht : m.okB (NormalizedEquationalTheory.table S) = true)
    (h : mergeB M m = true) :
    mergedAtB (NormalizedEquationalTheory.table S) m.op m.i m.u m.C m.n m.j m.h m.hi m.e = true ∧
    NormalConstruction.okB registry
      (Engine.Theories.Group.mergedSymbols m.op m.i m.u m.C) = true ∧
    Sig.funArity m.op = 2 ∧ Sig.funArity m.i = 1 ∧ Sig.funArity m.u = 0 ∧
    Sig.funArity m.C = m.n ∧ m.C ≠ m.op ∧ m.C ≠ m.i ∧ m.C ≠ m.u ∧
    (Sig.funSymbols.all fun f => !((m.belowTests registry S).inT f &&
      (Engine.Theories.Group.deductionM (Sig := Sig) m.op m.i m.u m.C m.n m.j m.h m.hi
        m.e).inT f)) = true := by
  obtain ⟨hm, -, -, -, -, -, -, hop, hi, hu, hC, hCo, hCi, hCu⟩ := Merge.facts ht
  simp only [mergeB, Bool.and_eq_true] at h
  exact ⟨hm, h.1.1.2, hop, hi, hu, hC, hCo, hCi, hCu, h.1.2⟩

theorem mergeB_over {m : Merge Sig} {d : Sig.FunSym} (ho : m.over = some d)
    (h : mergeB M m = true) :
    belowOkB (m.belowTests registry S) m.op m.i m.u m.C d m.h m.hi m.e = true ∧
    Sig.isDestructor d = false ∧
    NormalConstruction.okB registry (m.tests registry S).inT = true ∧
    rootsB M (inTable (S := S)) = true := by
  simp only [mergeB, ho, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩

theorem union_order {S₁ S₂ : Slice registry heads}
    {hd : ∀ g, S₁.tests.inT g = true → S₂.tests.inT g = false}
    (h₁ : S₁.order.isSome = true) (h₂ : S₂.order.isSome = true) :
    (S₁.union S₂ hd).order.isSome = true := by
  obtain ⟨c₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨c₂, e₂⟩ := Option.isSome_iff_exists.mp h₂
  simp [Slice.union, e₁, e₂]

/-- **The merged group's slices**: the merged group over those below (`belowSlice`), with the
rule over them where the table has one (`Slice.over`). -/
def mergeSlice (m : Merge Sig) (ht : m.okB (NormalizedEquationalTheory.table S) = true)
    (h : mergeB M m = true) :
    {S' : Slice registry heads // S'.tests = m.tests registry S ∧ S'.order.isSome = true} :=
  have hk := mergeB_cipher M ht h
  let B := belowSlice M heads m ht h
  have hc : Group.MergedLocal registry m.op m.i m.u m.C m.n m.j m.h m.hi m.e :=
    .ofCheck (M.carrier ▸ NormalizedEquationalTheory.mergedCarrier S M.layer M.disjoint hk.1)
      hk.2.1 M.normal.split hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2.1
      hk.2.2.2.2.2.2.2.1 hk.2.2.2.2.2.2.2.2.1
  let cipher := hc.slice heads
  have hd : ∀ g, B.1.1.tests.inT g = true → cipher.tests.inT g = false :=
    disjoint_of_check (by rw [B.2.1]; exact hk.2.2.2.2.2.2.2.2.2)
  let base := B.1.1.union cipher hd
  have hbase : base.tests = m.baseTests registry S := by
    show B.1.1.tests.union cipher.tests = _
    rw [B.2.1]; rfl
  match ho : m.over with
  | none => ⟨base, by rw [hbase]; simp [Merge.tests, ho], union_order heads B.2.2 rfl⟩
  | some d =>
      match hr : ruleAt (NormalizedEquationalTheory.table S) d m.C m.u m.e with
      | none => absurd ht (by rw [Merge.okB_none ho hr]; simp)
      | some (ps, qs, qs', x) =>
          have hT : (base.tests.union (Extracting.atTests registry.theory d)) =
              m.tests registry S := by
            rw [hbase]; simp [Merge.tests, ho]
          have hv := mergeB_over M ho h
          have hb : belowOkB B.1.1.tests m.op m.i m.u m.C d m.h m.hi m.e = true := by
            rw [B.2.1]; exact hv.1
          let laws : Extracting.OverLaws registry.theory base.tests d :=
            M.carrier ▸ NormalizedEquationalTheory.overLaws S M.layer M.disjoint hk.1
              (ruleAt_iff.mp hr) (Merge.overAt ht ho hr) (M.carrier ▸ B.1.1.onLayer) hb
          have horder : base.order.isSome = true := by
            obtain ⟨o, hO⟩ := Option.isSome_iff_exists.mp B.2.2
            simp only [base, Slice.union, hO]
            rfl
          ⟨base.over (B.1.1.unionRun cipher hd B.1.2 (hc.runClosure heads))
              (base.order.get horder)
              laws hv.2.1 (by rw [hT]; exact hv.2.2.1) M.normal.split
              (inJ := Engine.SymbolNormalizer.inLayer (NormalizedEquationalTheory.table S))
              (by rw [hT]; exact Merge.tests_inTable ht) (roots M hv.2.2.2), hT, rfl⟩

/-- **What additive Diffie–Hellman's slice reads of a registry** at a part that passes the ring
action's check, from the model's checks: normal construction's at the eight symbols, and the
other constructors' roots off the table's. -/
def ringActionLocal {syms : List Sig.FunSym} {a n z m o e nt g : Sig.FunSym}
    (h : ringActionAtB (NormalizedEquationalTheory.table S) syms a n z m o e nt g = true)
    (hok : NormalConstruction.okB registry
      (Engine.Theories.DHModule.symbolsAt a n z m o e nt g) = true)
    (hr : rootsB M (inTable (S := S)) = true) :
    DHModule.SliceLocal registry (ringActionSymbols h) where
  loc := ⟨Engine.Theories.DHModule.symbolsAt a n z m o e nt g, M.normal.split, hok⟩
  carrier := M.carrier ▸ NormalizedEquationalTheory.ringActionCarrier S M.layer M.disjoint h
  syms := DHModule.symbolsAt_iff (S := ringActionSymbols h)
  inJ := Engine.SymbolNormalizer.inLayer (NormalizedEquationalTheory.table S)
  inJ_of f hf := layer_mono (hasEntries_ringAction h)
    (layer_perSymbol ((DHModule.symbolsAt_iff (S := ringActionSymbols h) f).1 hf))
  roots := roots M hr

/-- **What a part's slice asks of the model beyond the part's check**, by the part's kind; a group
whose atoms merge, and a part with no check, get their slice only in a whole table. -/
def partB (whole : Bool) (p : TablePart Sig.toGTermSignature) : Bool :=
  let exempt := NormalConstruction.okB registry (exemptSymbols (S := S) whole p) &&
    Sig.funSymbols.all fun f => lawSymbols (S := S) whole p f == exemptSymbols (S := S) whole p f
  match p.kind with
  | some .nonCancelling => NormalConstruction.okB registry (inPart (S := S) p)
  | some (.cancelling op u) =>
      NormalConstruction.okB registry (Engine.Theories.Xor.xorSymbols op u) &&
        decide (Sig.funArity op = 2) && decide (Sig.funArity u = 0) &&
        rootsB M (inTable (S := S)) &&
        inTable (S := S) op && inTable (S := S) u
  | some (.group op i u) =>
      NormalConstruction.okB registry (Engine.Theories.Group.groupSymbols op i u) &&
        decide (Sig.funArity op = 2) && decide (Sig.funArity i = 1) && decide (Sig.funArity u = 0)
  | some (.extracting d) =>
      !Sig.isDestructor d &&
        NormalConstruction.okB registry
          (layer (restrict (NormalizedEquationalTheory.table S) p.sel)) &&
        rootsB M (inTable (S := S))
  | some (.ringAction a n z m o e nt g) =>
      NormalConstruction.okB registry (Engine.Theories.DHModule.symbolsAt a n z m o e nt g) &&
        rootsB M (inTable (S := S))
  | some .exempt => exempt
  | some (.merged op i u C h hi e n j o) =>
      whole && (mergeB M ⟨op, i, u, C, h, hi, e, n, j, o, p.syms⟩ || exempt)
  | none => whole && exempt

/-- A part's tests, by its kind. -/
def partTests (whole : Bool) (p : TablePart Sig.toGTermSignature) : TheoryDeduction Sig :=
  match p.kind with
  | some .nonCancelling => NonCancelling.deduction registry.theory (inPart (S := S) p)
  | some (.cancelling op u) => Xor.localTests op u
  | some (.group op i u) => Engine.Theories.Group.deduction op i u
  | some (.extracting d) =>
      Extracting.deduction registry.theory
        (layer (restrict (NormalizedEquationalTheory.table S) p.sel)) d
  | some (.merged op i u C h hi e n j o) =>
      let m : Merge Sig := ⟨op, i, u, C, h, hi, e, n, j, o, p.syms⟩
      if mergeB M m then m.tests registry S
      else Exempt.tests registry.theory (exemptSymbols (S := S) whole p)
  | some (.ringAction a n z m o e nt g) =>
      NormalForm.deduction registry.theory (Engine.Theories.DHModule.symbolsAt a n z m o e nt g)
        (DHModule.notFollowsAt a n m e g)
  | some .exempt | none => Exempt.tests registry.theory (exemptSymbols (S := S) whole p)

variable (heads : List (TransparentHead registry))
  (hc : CommutativeDeconstruction.Requirements registry)

/-- **The exempt slice** of a part, or of a whole table, with its layer-atom law `law`. -/
def exemptSlice (whole : Bool) (p : TablePart Sig.toGTermSignature)
    (hok : NormalConstruction.okB registry (exemptSymbols (S := S) whole p) = true)
    (hl : (Sig.funSymbols.all fun f =>
      lawSymbols (S := S) whole p f == exemptSymbols (S := S) whole p f) = true)
    (law : registry.theory.LayerAtomsLaw (lawSymbols (S := S) whole p)) : Slice registry heads :=
  Exempt.slice (registry := registry)
    (inE := Engine.SymbolNormalizer.inLayer (exemptTable (S := S) whole p)) hok M.normal.split
    hc (layerAtomsLaw_of_check law hl) heads

/-- **A part's slice**, from its check and what its kind asks of the model. -/
def partSlice (whole : Bool) (p : TablePart Sig.toGTermSignature)
    (hp : p.okB (NormalizedEquationalTheory.table S) = true) (h : partB M whole p = true) :
    Slice registry heads :=
  match hk : p.kind with
  | some .nonCancelling =>
      NonCancelling.slice
        (Engine.SymbolNormalizer.inLayer (restrict (NormalizedEquationalTheory.table S) p.sel))
        (by simp_all [partB]) M.normal.split
        ((tableCarrier M).partOffLayer p.sel (TablePart.partOk hp hk (by simp))
          (TablePart.nonCancelling hp hk)) heads
  | some (.cancelling op u) =>
      Xor.slice (Xor.PatternLocal.ofCheck
        (inJ := Engine.SymbolNormalizer.inLayer (NormalizedEquationalTheory.table S))
        (M.carrier ▸ NormalizedEquationalTheory.cancelCarrier S M.layer M.disjoint
          (TablePart.cancelAt hp hk))
        (by simp_all [partB]) M.normal.split (by simp_all [partB]) (by simp_all [partB])
        (roots M (by simp_all [partB])) (by simp_all [partB]) (by simp_all [partB])) heads
  | some (.group op i u) =>
      Group.slice (Group.PlainLocal.ofCheck
        (M.carrier ▸ NormalizedEquationalTheory.groupCarrier S M.layer M.disjoint
          (TablePart.groupAt hp hk))
        (by simp_all [partB]) M.normal.split (by simp_all [partB]) (by simp_all [partB])
        (by simp_all [partB])) heads
  | some (.extracting d) =>
      Extracting.slice
        ((tableCarrier M).partExtracting p.sel (TablePart.partOk hp hk (by simp)) d
          (TablePart.extracting hp hk))
        (by simp_all [partB]) (by simp_all [partB]) M.normal.split
        (inJ := Engine.SymbolNormalizer.inLayer (NormalizedEquationalTheory.table S))
        (fun _ h => layer_mono hasEntries_restrict h) (roots M (by simp_all [partB])) heads
  | some .exempt =>
      exemptSlice M heads hc whole p (by simp_all [partB]) (by simp_all [partB]) (by
        unfold lawSymbols
        split
        · exact M.carrier ▸ NormalizedEquationalTheory.tableLayer S M.layer M.disjoint
        · exact (tableCarrier M).partLayer p.sel (TablePart.partOk hp hk (by simp)))
  | some (.ringAction ..) =>
      (ringActionLocal M (TablePart.ringActionAt hp hk) (by simp_all [partB])
        (by simp_all [partB])).slice heads
  | some (.merged op i u C g gi ge n j o) =>
      have law : registry.theory.LayerAtomsLaw (lawSymbols (S := S) whole p) := by
        unfold lawSymbols
        split
        · exact M.carrier ▸ NormalizedEquationalTheory.tableLayer S M.layer M.disjoint
        · exfalso; simp_all [partB]
      let m : Merge Sig := ⟨op, i, u, C, g, gi, ge, n, j, o, p.syms⟩
      if hmb : mergeB M m = true then (mergeSlice M heads m (TablePart.merged hp hk) hmb).1
      else exemptSlice M heads hc whole p
        (by simp only [partB, hk, m, hmb, Bool.false_or, Bool.and_eq_true] at h; exact h.2.1)
        (by simp only [partB, hk, m, hmb, Bool.false_or, Bool.and_eq_true] at h; exact h.2.2)
        law
  | none =>
      have law : registry.theory.LayerAtomsLaw (lawSymbols (S := S) whole p) := by
        unfold lawSymbols
        split
        · exact M.carrier ▸ NormalizedEquationalTheory.tableLayer S M.layer M.disjoint
        · exfalso; simp_all [partB]
      exemptSlice M heads hc whole p
        (by simp only [partB, hk, Bool.and_eq_true] at h; exact h.2.1)
        (by simp only [partB, hk, Bool.and_eq_true] at h; exact h.2.2) law

theorem partSlice_tests (whole : Bool) (p : TablePart Sig.toGTermSignature)
    (hp : p.okB (NormalizedEquationalTheory.table S) = true) (h : partB M whole p = true) :
    (partSlice M heads hc whole p hp h).tests = partTests M whole p := by
  unfold partSlice partTests
  split <;> rename_i hk <;> simp only [hk] <;> (try rfl)
  rename_i op i u C g gi ge n j o
  by_cases hmb : mergeB M ⟨op, i, u, C, g, gi, ge, n, j, o, p.syms⟩ = true
  · rw [dite_eq_left_of_eq_true (eq_true hmb)]
    simp only [hmb, ↓reduceIte]
    exact (mergeSlice M heads _ _ hmb).2.1
  · simp [hmb]
    rfl

/-- **A part's layer-atom law**, the table's for a whole table. -/
theorem partLaw (whole : Bool) (p : TablePart Sig.toGTermSignature)
    (hp : p.okB (NormalizedEquationalTheory.table S) = true) (h : partB M whole p = true) :
    registry.theory.LayerAtomsLaw (lawSymbols (S := S) whole p) := by
  unfold lawSymbols
  split
  · exact M.carrier ▸ NormalizedEquationalTheory.tableLayer S M.layer M.disjoint
  · rename_i hw
    cases hk : p.kind with
    | none => simp_all [partB]
    | some k =>
        cases k with
        | merged => simp_all [partB]
        | _ => exact (tableCarrier M).partLayer p.sel (TablePart.partOk hp hk (by simp))

/-- That a part's law is at its tests' symbols. -/
def layerB (whole : Bool) (p : TablePart Sig.toGTermSignature) : Bool :=
  Sig.funSymbols.all fun f =>
    lawSymbols (S := S) whole p f == (partTests M whole p).inT f

/-- **What the united parts ask of the model, from `acc` on**: each part is disjoint from those
before it. -/
def disjointB (whole : Bool) (acc : TheoryDeduction Sig) :
    List (TablePart Sig.toGTermSignature) → Bool
  | [] => true
  | p :: ps =>
      Sig.funSymbols.all (fun f =>
        !(acc.inT f && (partTests M whole p).inT f)) &&
      disjointB whole (acc.union (partTests M whole p)) ps

/-- The parts' tests, united from `acc` on. -/
def testsFrom (whole : Bool) (acc : TheoryDeduction Sig) :
    List (TablePart Sig.toGTermSignature) → TheoryDeduction Sig
  | [] => acc
  | p :: ps => testsFrom whole (acc.union (partTests M whole p)) ps

/-- Whether a part gets the exempt slice. -/
def exemptPart (whole : Bool) (p : TablePart Sig.toGTermSignature) : Bool :=
  match p.kind with
  | some .nonCancelling | some (.cancelling ..) | some (.group ..) | some (.extracting ..)
  | some (.ringAction ..) => false
  | some .exempt | none => true
  | some (.merged op i u C h hi e n j o) =>
      !(whole && mergeB M ⟨op, i, u, C, h, hi, e, n, j, o, p.syms⟩)

theorem partSlice_order (whole : Bool) (p : TablePart Sig.toGTermSignature)
    (hp : p.okB (NormalizedEquationalTheory.table S) = true) (h : partB M whole p = true)
    (hx : exemptPart M whole p = false) :
    (partSlice M heads hc whole p hp h).order.isSome = true := by
  unfold partSlice
  split <;> rename_i hk
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [exemptPart, hk] at hx
  · rfl
  · rename_i op i u C g gi ge n j o
    dsimp only
    by_cases hmb : mergeB M ⟨op, i, u, C, g, gi, ge, n, j, o, p.syms⟩ = true
    · rw [dite_eq_left_of_eq_true (eq_true hmb)]; exact (mergeSlice M heads _ _ hmb).2.2
    · simp_all [exemptPart]
  · simp [exemptPart, hk] at hx

/-- **The parts' slices, united from `acc` on**, with their layer-atom laws. -/
def sliceFrom (whole : Bool) (acc : Slice registry heads)
    (lacc : registry.theory.LayerAtomsLaw acc.tests.inT) :
    (ps : List (TablePart Sig.toGTermSignature)) →
    (∀ p ∈ ps, p.okB (NormalizedEquationalTheory.table S) = true) →
    (ps.all fun p => partB M whole p && layerB M whole p) = true →
    disjointB M whole acc.tests ps = true →
    {S' : Slice registry heads // registry.theory.LayerAtomsLaw S'.tests.inT ∧
      S'.tests = testsFrom M whole acc.tests ps ∧
      (acc.order.isSome = true → (ps.any (exemptPart M whole)) = false →
        S'.order.isSome = true)}
  | [], _, _, _ => ⟨acc, lacc, rfl, fun h _ => h⟩
  | p :: ps, hp, hb, hd =>
      have hb' : partB M whole p = true ∧ layerB M whole p = true ∧
          (ps.all fun p => partB M whole p && layerB M whole p) =
            true := by
        simpa [Bool.and_eq_true, and_assoc] using hb
      have hd' := Bool.and_eq_true _ _ |>.mp hd
      let t := partSlice M heads hc whole p (hp p List.mem_cons_self) hb'.1
      have ht := partSlice_tests M heads hc whole p (hp p List.mem_cons_self) hb'.1
      let u := acc.union t (disjoint_of_check (by rw [ht]; exact hd'.1))
      have lt : registry.theory.LayerAtomsLaw t.tests.inT := by
        rw [ht]
        exact layerAtomsLaw_of_check (partLaw M whole p (hp p List.mem_cons_self) hb'.1) hb'.2.1
      let r := sliceFrom whole u (lacc.union lt) ps (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        hb'.2.2 (by show disjointB M _ (acc.tests.union t.tests) _ = true; rw [ht]; exact hd'.2)
      ⟨r.1, r.2.1,
        r.2.2.1.trans (by show testsFrom M _ (acc.tests.union t.tests) ps = _; rw [ht]; rfl),
        fun ho hx => r.2.2.2 (union_order heads ho (partSlice_order M heads hc whole p _ hb'.1
          (by simp_all))) (by simp_all)⟩


/-- The table's symbols are constructors, as the carrier's construction laws ask. -/
abbrev constructorsB (S : Symbols Sig.toGTermSignature) : Bool :=
  Sig.funSymbols.all fun f =>
    (NormalizedEquationalTheory.table S).isOpaque f || !Sig.isDestructor f

/-- **What the criteria of the table's parts `Q` ask of the model**, decided by the kernel: each
part's slice and its layer-atom law, their union, the facts the criteria read of it, and, with no
exempt part, the commutative symbols. -/
def okB (Q : Parts S) : Bool :=
  match Q.parts with
  | [] => false
  | p :: ps =>
    let U := (testsFrom M Q.whole
      (partTests M Q.whole p) ps).inT
    ((p :: ps).all fun q => partB M Q.whole q && layerB M Q.whole q) &&
      disjointB M Q.whole
        (partTests M Q.whole p) ps &&
      CommutativeDeconstruction.okB registry && NormalConstruction.okB registry U && rootsB M U &&
      registry.rules.all (NormalDeduction.readerOkB registry U) &&
      ((p :: ps).any (exemptPart M Q.whole) || registry.theory.commutative.all U)

/-- The symbols of the parts' union. -/
def unitedInT (Q : Parts S) : Sig.FunSym → Bool :=
  match Q.parts with
  | [] => fun _ => false
  | p :: ps => (testsFrom M Q.whole (partTests M Q.whole p) ps).inT

/-- **The union of the parts' slices**, with the facts the criteria read of it. -/
def united (Q : Parts S) (h : okB M Q = true) (heads : List (TransparentHead registry)) :
    {S' : Slice registry heads // Slice.Facts registry S'.tests.inT ∧
      S'.tests.inT = unitedInT M Q ∧
      (Q.parts.any (exemptPart M Q.whole) = false → S'.order.isSome = true)} :=
  match hq : Q.parts with
  | [] => absurd h (by simp [okB, hq])
  | p :: ps =>
    have hall : ((p :: ps).all fun q =>
        partB M Q.whole q && layerB M Q.whole q) = true := by
      simp only [okB, hq, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1
    have hc : CommutativeDeconstruction.Requirements registry :=
      ⟨by simp only [okB, hq, Bool.and_eq_true] at h; exact h.1.1.1.1.2⟩
    have hp : ∀ q ∈ p :: ps, q.okB (NormalizedEquationalTheory.table S) = true :=
      hq ▸ Q.ok
    have hb₀ : partB M Q.whole p = true ∧ layerB M Q.whole p = true ∧
        (ps.all fun q => partB M Q.whole q && layerB M Q.whole q) = true := by
      simpa [Bool.and_eq_true, and_assoc] using hall
    let t := partSlice M heads hc Q.whole p (hp p List.mem_cons_self) hb₀.1
    have ht := partSlice_tests M heads hc Q.whole p (hp p List.mem_cons_self) hb₀.1
    have lt : registry.theory.LayerAtomsLaw t.tests.inT := by
      rw [ht]
      exact layerAtomsLaw_of_check (partLaw M Q.whole p (hp p List.mem_cons_self) hb₀.1) hb₀.2.1
    let r := sliceFrom M heads hc Q.whole t lt ps (fun q hq' => hp q (List.mem_cons_of_mem _ hq'))
      hb₀.2.2 (by
        rw [ht]; simp only [okB, hq, Bool.and_eq_true] at h; exact h.1.1.1.1.1.2)
    have hT : r.1.tests.inT = unitedInT M Q := by
      rw [r.2.2.1, ht]; simp [unitedInT, hq]
    ⟨r.1,
      { split := M.normal.split
        ok := by
          rw [hT]; simp only [okB, unitedInT, hq, Bool.and_eq_true] at h ⊢; exact h.1.1.1.2
        layer := r.2.1
        roots := roots M (by
          rw [hT]; simp only [okB, unitedInT, hq, Bool.and_eq_true] at h ⊢; exact h.1.1.2)
        readers := by
          rw [hT]; simp only [okB, unitedInT, hq, Bool.and_eq_true] at h ⊢; exact h.1.2
        commutative := hc }, hT, fun hx => by
        simp only [List.any_cons, Bool.or_eq_false_iff] at hx
        exact r.2.2.2 (partSlice_order M heads hc Q.whole p _ hb₀.1 hx.1) hx.2⟩

/-- The union of the parts' slices. -/
abbrev slices (Q : Parts S) (h : okB M Q = true) (heads : List (TransparentHead registry)) :
    Slice registry heads :=
  (united M Q h heads).1

/-- Whether the model gets all of the built-in criteria: no part is exempt, and it passes fresh
names' check and those of the carrier's construction laws. -/
def fullB (Q : Parts S) : Bool :=
  !Q.parts.any (exemptPart M Q.whole) && FreshNames.constructOkB registry &&
    (Q.keeps || keepsB (NormalizedEquationalTheory.table S)) && constructorsB S &&
    M.layer.rhsConstructorB

/-- **Fresh names' evidence**, from fresh names' check of the rules and those of the carrier's
construction laws in `fullB`. -/
def construction (Q : Parts S) (hx : fullB M Q = true) : FreshNames.Construction registry :=
  have hf : (!Q.parts.any (exemptPart M Q.whole) && FreshNames.constructOkB registry &&
      (Q.keeps || keepsB (NormalizedEquationalTheory.table S)) && constructorsB S &&
      M.layer.rhsConstructorB) = true := hx
  have hk : keepsB (NormalizedEquationalTheory.table S) = true := by
    simp only [Bool.and_eq_true] at hf
    cases hQ : Q.keeps
    · simpa [hQ] using hf.1.1.2
    · exact Q.keeps_ok hQ
  .ofCheck (by simp only [Bool.and_eq_true] at hf; exact hf.1.1.1.2)
    (M.carrier ▸ NormalizedEquationalTheory.constructionLaws S M.layer M.disjoint hk
      (by simp only [Bool.and_eq_true] at hf; exact hf.1.2)
      (by simp only [Bool.and_eq_true] at hf; exact hf.2))

/-- **All of the built-in criteria the table's parts `Q` enable**, where no part is exempt, from
the union of the parts' slices and its order closure. -/
def enabled (Q : Parts S) (h : okB M Q = true) (hx : fullB M Q = true)
    (heads : List (TransparentHead registry)) : Enabled registry heads :=
  let U := united M Q h heads
  have hf : (!Q.parts.any (exemptPart M Q.whole) && FreshNames.constructOkB registry &&
      (Q.keeps || keepsB (NormalizedEquationalTheory.table S)) && constructorsB S &&
      M.layer.rhsConstructorB) = true := hx
  have hx' : Q.parts.any (exemptPart M Q.whole) = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf; exact hf.1.1.1.1
  have hcT : registry.theory.commutative.all U.1.tests.inT = true := by
    rw [U.2.2.1]
    unfold okB at h
    unfold unitedInT
    split at h
    · cases h
    · rename_i hq
      simp only [hq] at hx' ⊢
      simp only [hx', Bool.false_or] at h
      exact (Bool.and_eq_true _ _).mp h |>.2
  ⟨U.1.orderRequirements U.2.1 (U.1.order.get (U.2.2.2 hx')) hcT,
    U.1.fresh (construction M Q hx)⟩

/-- **The criteria up to the commutative criterion the table's parts `Q` enable**, from the union
of the parts' slices. -/
def upTo (Q : Parts S) (h : okB M Q = true) : UpToCommutative registry :=
  let U := united M Q h []
  ⟨U.1.requirements U.2.1, U.2.1.commutative⟩

/-- **The criteria a theory enables through its table parts**, proved once (`TableParts`): a
theory's own criteria come first, this where it states none. -/
instance (priority := low) ofTableParts [TableParts T] : TheoryCriteria T where
  okB M := okB M (.ofTheory M)
  fullB M := fullB M (.ofTheory M)
  enabled M h hx heads := enabled M (.ofTheory M) h hx heads
  upTo M h := upTo M (.ofTheory M) h

end Tamalean.Metatheory.Theories.TableCriteria
