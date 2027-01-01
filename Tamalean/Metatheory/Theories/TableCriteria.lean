module

public import Tamalean.Metatheory.Theories.TheoryCriteria
public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Metatheory.Theories.NonCancelling
public import Tamalean.Metatheory.Theories.Exempt
public import Tamalean.Metatheory.Theories.Extracting
public import Tamalean.Metatheory.Theories.Xor.Slice
public import Tamalean.Metatheory.Theories.Group.Slice
public import Tamalean.Metatheory.Theories.Group.MergedSlice
public import Tamalean.Metatheory.Theories.ExtractingOver
public import Tamalean.Metatheory.Theories.SymbolNormalizer.OverParts
public import Tamalean.Metatheory.Proof.Checker.RedundancyStack

/-!
# The criteria a table's theories enable

A theory whose normalizer is a table states the criteria it enables through the table's parts
(`TablePart`): each part gets the slice of the check it passes (non-cancelling, cancelling, group,
extracting) or the exempt slice, and the model the slices' union (`Slice.union`).  With no exempt
part the union has an order closure, and the model gets all of the built-in criteria; otherwise
those up to the commutative criterion.  The parts are the theory's, proved once (`TableParts`)
and renamed into the model's symbols, or the table's, checked at the model (`Parts`).  Every check
is decided by the kernel at the model (`okB`).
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
  | [⟨_, none⟩] => true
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

/-! ## A whole table with a group whose atoms merge -/

/-- **The rule at `d` that extracts over a group whose atoms merge**, as `extRules` writes it, with
its patterns, where the table's entry at `d` is of that form. -/
def ruleAt (P : SymbolNormalizer Sig.toGTermSignature) (d C u e : Sig.FunSym) :
    Option (List (GTermPattern Sig.toGTermSignature) × List (GTermPattern Sig.toGTermSignature) ×
      List (GTermPattern Sig.toGTermSignature) × TermMetaId) :=
  match P.lookup d with
  | some (.root (.rules [(.func d₁ (.func C₁ ps :: qs), .metaVar x),
      (.func d₂ (.func u₂ [] :: qs'), .func e₂ [])])) =>
      if d₁ = d ∧ C₁ = C ∧ d₂ = d ∧ u₂ = u ∧ e₂ = e then some (ps, qs, qs', x)
      else none
  | _ => none

theorem ruleAt_lookup {P : SymbolNormalizer Sig.toGTermSignature} {d C u e : Sig.FunSym}
    {ps qs qs' : List (GTermPattern Sig.toGTermSignature)} {x : TermMetaId}
    (h : ruleAt P d C u e = some (ps, qs, qs', x)) :
    P.lookup d = some (.root (.rules (extRules d C u e ps qs qs' x))) := by
  unfold ruleAt at h
  split at h
  · rename_i hL
    split at h
    · rename_i hx
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hx
      cases h
      exact hL
    · cases h
  · cases h

/-- **A whole table's group whose atoms merge**, as the table proposes it (`overShape`,
`mergedShape`): the group at `op`, `i`, `u` whose atoms `C` (arity `n`, position `j`) merge over
the group at `h`, `hi`, `e`, the rule over it at `d` where it has one, and the table's other
symbols `rest`. -/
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
  rest : List Sig.FunSym

/-- The group `overShape` or `mergedShape` proposes for a whole table at the symbols `names`, as
the frontend reads it: the rule over it where its checks pass, else the merged group where its
checks pass. -/
def mergeOf (names : List Sig.FunSym) : Option (Merge Sig) :=
  let P := NormalizedEquationalTheory.table S
  let pre (m : Merge Sig) : Bool :=
    mergedAtB P m.op m.i m.u m.C m.n m.j m.h m.hi m.e &&
      partOkB P (fun f => m.rest.contains f) &&
      nonCancellingB (restrict P (fun f => m.rest.contains f)) &&
      match m.over with
      | some d =>
          match ruleAt P d m.C m.u m.e with
          | some (ps, qs, qs', x) => overAtB P d m.C m.u m.e ps qs qs' x m.op m.i m.n m.j m.h m.hi
          | none => false
      | none => true
  let rest (syms : List Sig.FunSym) := names.filter (!syms.contains ·)
  let merged : Option (Merge Sig) :=
    match mergedShape P with
    | some ([op, i, u, C, h, hi, e], n, j) =>
        let m : Merge Sig := ⟨op, i, u, C, h, hi, e, n, j, none, rest [op, i, u, C, h, hi, e]⟩
        if [op, i, u, C, h, hi, e].all names.contains && pre m then some m else none
    | _ => none
  match overShape P with
  | some ([d, op, i, u, C, h, hi, e], n, j) =>
      let m : Merge Sig :=
        ⟨op, i, u, C, h, hi, e, n, j, some d, rest [d, op, i, u, C, h, hi, e]⟩
      if [d, op, i, u, C, h, hi, e].all names.contains && pre m then some m else merged
  | _ => merged

namespace Merge

variable (m : Merge Sig)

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

/-- The tests of the whole table: the merged group's, with the rule's over them where one is. -/
def tests (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) : TheoryDeduction Sig :=
  match m.over with
  | some d => (m.baseTests registry S).union (Extracting.atTests registry.theory d)
  | none => m.baseTests registry S

end Merge

/-- **What the merged group's slices ask of the model**: the lower group's, the other symbols'
where there are some, the merged group's, their disjointness, and the rule's over them. -/
def mergeB (m : Merge Sig) : Bool :=
  let P := NormalizedEquationalTheory.table S
  let disj (a b : Sig.FunSym → Bool) := Sig.funSymbols.all fun f => !(a f && b f)
  P.groupAtB m.h m.hi m.e &&
    NormalConstruction.okB registry (Engine.Theories.Group.groupSymbols m.h m.hi m.e) &&
    decide (Sig.funArity m.h = 2) && decide (Sig.funArity m.hi = 1) &&
    decide (Sig.funArity m.e = 0) &&
    (m.rest.isEmpty ||
      partOkB P m.restSel && nonCancellingB (restrict P m.restSel) &&
        NormalConstruction.okB registry (m.keys S) &&
        disj (Engine.Theories.Group.deduction (Sig := Sig) m.h m.hi m.e).inT
          (NonCancelling.deduction registry.theory (m.keys S)).inT) &&
    mergedAtB P m.op m.i m.u m.C m.n m.j m.h m.hi m.e &&
    NormalConstruction.okB registry (Engine.Theories.Group.mergedSymbols m.op m.i m.u m.C) &&
    decide (Sig.funArity m.op = 2) && decide (Sig.funArity m.i = 1) &&
    decide (Sig.funArity m.u = 0) && decide (Sig.funArity m.C = m.n) && decide (m.C ≠ m.op) &&
    decide (m.C ≠ m.i) && decide (m.C ≠ m.u) &&
    disj (m.belowTests registry S).inT
      (Engine.Theories.Group.deductionM (Sig := Sig) m.op m.i m.u m.C m.n m.j m.h m.hi m.e).inT &&
    match m.over with
    | some d =>
        (match ruleAt P d m.C m.u m.e with
          | some (ps, qs, qs', x) => overAtB P d m.C m.u m.e ps qs qs' x m.op m.i m.n m.j m.h m.hi
          | none => false) &&
        belowOkB (m.belowTests registry S) m.op m.i m.u m.C d m.h m.hi m.e &&
        !Sig.isDestructor d && NormalConstruction.okB registry (m.tests registry S).inT &&
        rootsB M (m.tests registry S).inT
    | none => true

variable (heads : List (TransparentHead registry))

/-- **The slices below the merged group**, with their closure on any run: the lower group's, with
the other symbols' where there are some. -/
def belowSlice (m : Merge Sig) (h : mergeB M m = true) :
    {B : (B : Slice registry heads) × RunClosure registry B.tests heads //
      B.1.tests = m.belowTests registry S ∧ B.1.order.isSome = true} :=
  have hl : Group.PlainLocal registry m.h m.hi m.e :=
    .ofCheck (M.carrier ▸ NormalizedEquationalTheory.groupCarrier S M.layer M.disjoint
        (by simp_all [mergeB])) (by simp_all [mergeB]) M.normal.split (by simp_all [mergeB])
      (by simp_all [mergeB]) (by simp_all [mergeB])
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
      exact ⟨by simp_all, by simp_all, by simp_all, by simp_all⟩
    have off := (tableCarrier M).partOffLayer m.restSel hk.1 hk.2.1
    let keys := NonCancelling.slice (m.keys S) hk.2.2.1 M.normal.split off heads
    have hd := disjoint_of_check hk.2.2.2
    ⟨⟨low.union keys hd, low.unionRun keys hd (hl.runClosure heads)
        (NonCancelling.checkedRunClosure (m.keys S) hk.2.2.1 M.normal.split off heads)⟩,
      by simp [Merge.belowTests, hr, low, keys, Group.slice, NonCancelling.slice, Slice.union],
      rfl⟩

theorem mergeB_cipher {m : Merge Sig} (h : mergeB M m = true) :
    mergedAtB (NormalizedEquationalTheory.table S) m.op m.i m.u m.C m.n m.j m.h m.hi m.e = true ∧
    NormalConstruction.okB registry
      (Engine.Theories.Group.mergedSymbols m.op m.i m.u m.C) = true ∧
    Sig.funArity m.op = 2 ∧ Sig.funArity m.i = 1 ∧ Sig.funArity m.u = 0 ∧
    Sig.funArity m.C = m.n ∧ m.C ≠ m.op ∧ m.C ≠ m.i ∧ m.C ≠ m.u ∧
    (Sig.funSymbols.all fun f => !((m.belowTests registry S).inT f &&
      (Engine.Theories.Group.deductionM (Sig := Sig) m.op m.i m.u m.C m.n m.j m.h m.hi
        m.e).inT f)) = true := by
  simp only [mergeB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

theorem mergeB_over {m : Merge Sig} {d : Sig.FunSym} (ho : m.over = some d)
    {ps qs qs' : List (GTermPattern Sig.toGTermSignature)} {x : TermMetaId}
    (hr : ruleAt (NormalizedEquationalTheory.table S) d m.C m.u m.e = some (ps, qs, qs', x))
    (h : mergeB M m = true) :
    overAtB (NormalizedEquationalTheory.table S) d m.C m.u m.e ps qs qs' x m.op m.i m.n m.j m.h
      m.hi = true ∧
    belowOkB (m.belowTests registry S) m.op m.i m.u m.C d m.h m.hi m.e = true ∧
    Sig.isDestructor d = false ∧
    NormalConstruction.okB registry (m.tests registry S).inT = true ∧
    rootsB M (m.tests registry S).inT = true := by
  simp only [mergeB, ho, hr, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

theorem mergeB_none {m : Merge Sig} {d : Sig.FunSym} (ho : m.over = some d)
    (hr : ruleAt (NormalizedEquationalTheory.table S) d m.C m.u m.e = none) :
    mergeB M m = false := by
  simp [mergeB, ho, hr]

theorem union_order {S₁ S₂ : Slice registry heads}
    {hd : ∀ g, S₁.tests.inT g = true → S₂.tests.inT g = false}
    (h₁ : S₁.order.isSome = true) (h₂ : S₂.order.isSome = true) :
    (S₁.union S₂ hd).order.isSome = true := by
  obtain ⟨c₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨c₂, e₂⟩ := Option.isSome_iff_exists.mp h₂
  simp [Slice.union, e₁, e₂]

/-- **The merged group's slices**: the merged group over those below (`belowSlice`), with the
rule over them where the table has one (`Slice.over`). -/
def mergeSlice (m : Merge Sig) (h : mergeB M m = true) :
    {S' : Slice registry heads // S'.tests = m.tests registry S ∧ S'.order.isSome = true} :=
  have hk := mergeB_cipher M h
  let B := belowSlice M heads m h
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
      | none => absurd h (by rw [mergeB_none M ho hr]; simp)
      | some (ps, qs, qs', x) =>
          have hT : (base.tests.union (Extracting.atTests registry.theory d)) =
              m.tests registry S := by
            rw [hbase]; simp [Merge.tests, ho]
          have hv := mergeB_over M ho hr h
          have hb : belowOkB B.1.1.tests m.op m.i m.u m.C d m.h m.hi m.e = true := by
            rw [B.2.1]; exact hv.2.1
          let laws : Extracting.OverLaws registry.theory base.tests d :=
            M.carrier ▸ NormalizedEquationalTheory.overLaws S M.layer M.disjoint hk.1
              (ruleAt_lookup hr) hv.1 (M.carrier ▸ B.1.1.onLayer) hb
          have horder : base.order.isSome = true := by
            obtain ⟨o, hO⟩ := Option.isSome_iff_exists.mp B.2.2
            simp only [base, Slice.union, hO]
            rfl
          ⟨base.over (B.1.1.unionRun cipher hd B.1.2 (hc.runClosure heads))
              (base.order.get horder)
              laws hv.2.2.1 (by rw [hT]; exact hv.2.2.2.1) M.normal.split
              (roots M (by rw [hT]; exact hv.2.2.2.2)), hT, rfl⟩

/-- **What a part's slice asks of the model beyond the part's check**, by the part's kind; a part
with no check gets the exempt slice only in a whole table. -/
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
  | some .exempt => exempt
  | none => whole && match mergeOf (S := S) p.syms with
    | some m => mergeB M m || exempt
    | none => exempt

/-- A part's tests, by its kind. -/
def partTests (whole : Bool) (p : TablePart Sig.toGTermSignature) : TheoryDeduction Sig :=
  match p.kind with
  | some .nonCancelling => NonCancelling.deduction registry.theory (inPart (S := S) p)
  | some (.cancelling op u) => Xor.localTests op u
  | some (.group op i u) => Engine.Theories.Group.deduction op i u
  | some (.extracting d) =>
      Extracting.deduction registry.theory
        (layer (restrict (NormalizedEquationalTheory.table S) p.sel)) d
  | some .exempt => Exempt.tests registry.theory (exemptSymbols (S := S) whole p)
  | none => match mergeOf (S := S) p.syms with
    | some m => if mergeB M m then m.tests registry S
      else Exempt.tests registry.theory (exemptSymbols (S := S) whole p)
    | none => Exempt.tests registry.theory (exemptSymbols (S := S) whole p)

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
        ((tableCarrier M).partOffLayer p.sel (TablePart.partOk hp hk)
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
      Extracting.slice ((tableCarrier M).partExtracting p.sel (TablePart.partOk hp hk) d
          (TablePart.extracting hp hk))
        (by simp_all [partB]) (by simp_all [partB]) M.normal.split
        (inJ := Engine.SymbolNormalizer.inLayer (NormalizedEquationalTheory.table S))
        (fun _ h => layer_restrict h) (roots M (by simp_all [partB])) heads
  | some .exempt =>
      exemptSlice M heads hc whole p (by simp_all [partB]) (by simp_all [partB]) (by
        unfold lawSymbols
        split
        · exact M.carrier ▸ NormalizedEquationalTheory.tableLayer S M.layer M.disjoint
        · exact (tableCarrier M).partLayer p.sel (TablePart.partOk hp hk))
  | none =>
      have law : registry.theory.LayerAtomsLaw (lawSymbols (S := S) whole p) := by
        unfold lawSymbols
        split
        · exact M.carrier ▸ NormalizedEquationalTheory.tableLayer S M.layer M.disjoint
        · exfalso; simp_all [partB]
      match hmo : mergeOf (S := S) p.syms with
      | some m =>
          if hmb : mergeB M m = true then (mergeSlice M heads m hmb).1
          else exemptSlice M heads hc whole p
            (by simp only [partB, hk, hmo, hmb, Bool.false_or, Bool.and_eq_true] at h; exact h.2.1)
            (by simp only [partB, hk, hmo, hmb, Bool.false_or, Bool.and_eq_true] at h; exact h.2.2)
            law
      | none =>
          exemptSlice M heads hc whole p
            (by simp only [partB, hk, hmo, Bool.and_eq_true] at h; exact h.2.1)
            (by simp only [partB, hk, hmo, Bool.and_eq_true] at h; exact h.2.2) law

theorem partSlice_tests (whole : Bool) (p : TablePart Sig.toGTermSignature)
    (hp : p.okB (NormalizedEquationalTheory.table S) = true) (h : partB M whole p = true) :
    (partSlice M heads hc whole p hp h).tests = partTests M whole p := by
  unfold partSlice partTests
  split <;> rename_i hk <;> simp only [hk] <;> (try rfl)
  split <;> rename_i hmo <;> simp only [hmo] <;> (try rfl)
  rename_i m
  split
  · exact (mergeSlice M heads m _).2.1
  · rfl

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
    | some k => exact (tableCarrier M).partLayer p.sel (TablePart.partOk hp hk)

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
  | some .nonCancelling | some (.cancelling ..) | some (.group ..) | some (.extracting ..) => false
  | some .exempt => true
  | none => match mergeOf (S := S) p.syms with
    | some m => !(whole && mergeB M m)
    | none => true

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
  · dsimp only
    split
    · rename_i m hmo
      dsimp only
      by_cases hmb : mergeB M m = true
      · rw [dite_eq_left_of_eq_true (eq_true hmb)]; exact (mergeSlice M heads m hmb).2.2
      · simp_all [exemptPart]
    · simp_all [exemptPart]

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
exempt part, the commutative symbols, fresh names' check and the carrier's construction laws. -/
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
      ((p :: ps).any (exemptPart M Q.whole) ||
        registry.theory.commutative.all U && FreshNames.constructOkB registry &&
          (Q.keeps || keepsB (NormalizedEquationalTheory.table S)) && constructorsB S &&
          M.layer.rhsConstructorB)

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

/-- Whether the model gets all of the built-in criteria: no part is exempt. -/
def fullB (Q : Parts S) : Bool := !Q.parts.any (exemptPart M Q.whole)

/-- **All of the built-in criteria the table's parts `Q` enable**, where no part is exempt, from
the union of the parts' slices and its order closure. -/
def enabled (Q : Parts S) (h : okB M Q = true) (hx : fullB M Q = true)
    (heads : List (TransparentHead registry)) : Enabled registry heads :=
  let U := united M Q h heads
  have hx' : Q.parts.any (exemptPart M Q.whole) = false := by simpa [fullB] using hx
  have hf : (registry.theory.commutative.all U.1.tests.inT &&
      FreshNames.constructOkB registry &&
      (Q.keeps || keepsB (NormalizedEquationalTheory.table S)) && constructorsB S &&
      M.layer.rhsConstructorB) = true := by
    rw [U.2.2.1]
    unfold okB at h
    unfold unitedInT
    split at h
    · cases h
    · rename_i hq
      simp only [hq] at hx' ⊢
      simp only [hx', Bool.false_or] at h
      exact (Bool.and_eq_true _ _).mp h |>.2
  have hcT : registry.theory.commutative.all U.1.tests.inT = true := by
    simp only [Bool.and_eq_true] at hf; exact hf.1.1.1.1
  have hco : FreshNames.constructOkB registry = true := by
    simp only [Bool.and_eq_true] at hf; exact hf.1.1.1.2
  have hk : keepsB (NormalizedEquationalTheory.table S) = true := by
    simp only [Bool.and_eq_true] at hf
    cases hQ : Q.keeps
    · simpa [hQ] using hf.1.1.2
    · exact Q.keeps_ok hQ
  have hcons : constructorsB S = true := by
    simp only [Bool.and_eq_true] at hf; exact hf.1.2
  have hrhs : M.layer.rhsConstructorB = true := by
    simp only [Bool.and_eq_true] at hf; exact hf.2
  ⟨U.1.orderRequirements U.2.1 (U.1.order.get (U.2.2.2 hx')) hcT,
    U.1.fresh (.ofCheck hco (M.carrier ▸ NormalizedEquationalTheory.constructionLaws
      S M.layer M.disjoint hk hcons hrhs))⟩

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
