module

public import Tamalean.Metatheory.SplitAttacker.Statements
public import Tamalean.Metatheory.SplitAttacker.Bridge
public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Metatheory.Theories.Xor.Slice
public import Tamalean.Metatheory.Normalized.TraceReplay

/-!
# Normal deduction with a union symbol next to a theory that cancels

A model over pairing, xor and multiset union, written by hand: the frontend takes one base theory.
Its registry has xor's deconstruction rules and the union deconstruction `d_mun`, which reads `KD`
of a union.  Normal deduction accepts such a registry with `mun` among the union symbols of its
requirements (`NormalDeduction.Requirements.unions`): where the new run knows a union only by
construction, the union's block answers `d_mun` (`NormalDeduction.unionAnswer`).

What is checked here:

* the registry's rules, and that `d_mun` passes the check of the rules that read `KD` only as a
  union symbol's rule;
* normal deduction's requirements for the registry, with xor's slice and `mun` as union symbol;
* the elimination of a trace in which the old run has `KD(~a ++ ~b ++ ~c)` from a deconstruction of
  a single name and takes `~a ++ ~b` out of it, where the new run knows the union only by
  construction: the block takes `~a` out of the received `~a ++ ~c`, coerces it and builds
  `~a ++ ~b`, by `decide +kernel`; and, from the requirements, that its result is valid, meets the
  criterion and keeps the labels.
-/

@[expose] public section

namespace Tamalean.Test.Redundancy.UnionAnswer

open Tamalean.Metatheory Tamalean.Engine Tamalean.Spec
open Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine.Theories.Xor (xorSymbols)
open GTermPattern (x y)

inductive Fact | St deriving DecidableEq
inductive Action | Secret deriving DecidableEq

def FA : FASig where
  FactSym := Fact
  factArity _ := 1
  persistent _ := false
  factName _ := "St"
  ActionSym := Action
  actionArity _ := 1
  actionName _ := "Secret"

def theories : List Theory :=
  [Theories.Pairing.theory, Theories.Xor.theory, Theories.Multiset.theory]

abbrev S : GProtocolSignature := Model.sig theories FA

namespace Fun
def pair : S.FunSym := ⟨Theories.Pairing.pair, by decide⟩
def fst : S.FunSym := ⟨Theories.Pairing.fst, by decide⟩
def snd : S.FunSym := ⟨Theories.Pairing.snd, by decide⟩
def xor : S.FunSym := ⟨Theories.Xor.xor, by decide⟩
def zero : S.FunSym := ⟨Theories.Xor.zero, by decide⟩
def mun : S.FunSym := ⟨Theories.Multiset.mun, by decide⟩
end Fun

/-- `[Fr(~a), Fr(~b), Fr(~c), Fr(~k)] --[Secret(~a)]-> [Out(~a ++ ~c), Out(~b), Out(~k)]`. -/
def leak : GLawfulProtocolRule S where
  rule :=
    { name := "Leak", params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩],
      premises := [.Fr x, .Fr y, .Fr (.metaVar ⟨2⟩), .Fr (.metaVar ⟨3⟩)],
      actions := [.ProtoAction .Secret [x]],
      conclusions := [.Out (.func Fun.mun [x, .metaVar ⟨2⟩]), .Out y, .Out (.metaVar ⟨3⟩)] }

@[reducible] def model : DYModel FA := { theories, protocolRules := [leak] }

abbrev interp : Interpretation theories S := .embed theories FA

abbrev imgs : List (SplitAttacker.TheoryImage S) := SplitAttacker.images interp

def fstAxiom : GRewriteRule S.toGTermSignature :=
  { head := Fun.fst, args := [.func Fun.pair [x, y]], rhs := x }
def sndAxiom : GRewriteRule S.toGTermSignature :=
  { head := Fun.snd, args := [.func Fun.pair [x, y]], rhs := y }

instance destructors : DestructorRules S.toGTermSignature where
  rules := [fstAxiom, sndAxiom]
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

/-! ## The registry and its carrier -/

abbrev registry : GRuleRegistry S := SplitAttacker.registry imgs model.protocolRules

/-- xor's deconstruction rules, and the union deconstruction at `mun`. -/
example : registry.rules.map (·.rule.name) =
    ["fr", "coerce", "pub", "gen_fresh", "isend", "irecv", "ku_pair", "ku_xor", "ku_zero",
      "ku_mun", "kd_fst", "kd_snd", "d_xor_0", "d_xor_1", "d_mun", "Leak"] := by decide +kernel

example : SplitAttacker.unionSymbols imgs = [Fun.mun] := by decide +kernel

def xorSyms : Engine.Theories.Xor.Symbols S.toGTermSignature :=
  TheoryImpl.symbolsIn (T := Theories.Xor.theory) (interp.map (by simp [theories]))
def munSyms : Engine.Theories.Multiset.Symbols S.toGTermSignature :=
  TheoryImpl.symbolsIn (T := Theories.Multiset.theory) (interp.map (by simp [theories]))

/-- xor's theory and multiset union's. -/
def XM : TheoryList S.toGTermSignature := ⟨[.of xorSyms, .of munSyms], by decide⟩

theorem disjoint : destructors.DisjointFrom (NormalizedEquationalTheory.rtheory XM) :=
  ⟨by decide, by decide, by decide⟩

instance : RegistryCarrier registry :=
  ⟨NormalizedEquationalTheory.carrier XM destructors disjoint⟩

theorem split : KnowledgeInvariant.ProtocolSplit registry (SplitAttacker.destructorRules imgs)
    model.protocolRules (SplitAttacker.theorySymbols imgs) (SplitAttacker.unionSymbols imgs) :=
  SplitAttacker.protocolSplit imgs (by decide) (by decide +kernel)

/-- xor's theory symbols. -/
abbrev inT : S.FunSym → Bool := xorSymbols Fun.xor Fun.zero

/-- `d_mun` reads `KD` of a union: the check of normal deduction alone refuses it… -/
example : registry.rules.all (NormalDeduction.readerOkB registry inT) = false := by
  decide +kernel

/-- …and accepts it as the rule of a union symbol. -/
theorem readers : registry.rules.all (NormalDeduction.readerOrUnionB registry inT [Fun.mun]) =
    true := by
  decide +kernel

/-! ## What the carrier has -/

theorem ok : NormalConstruction.okB registry inT = true := by decide +kernel

theorem xorCarrier : Xor.CancelCarrier registry.theory Fun.xor Fun.zero :=
  NormalizedEquationalTheory.cancelCarrier XM destructors disjoint (by decide +kernel)

theorem layer : registry.theory.LayerAtomsLaw inT :=
  layerAtomsLaw_of_check
    (((NormalizedEquationalTheory.tableCarrier XM destructors disjoint).of_hasEntries
      (Xor.laws xorSyms.xor xorSyms.zero)
      (XM.hasEntries (A := .of xorSyms) (by simp [XM]))).layerAtomsLaw
        (Xor.laws xorSyms.xor xorSyms.zero))
    (by decide +kernel)

/-- `mun` is a union of the carrier's rewrite theory. -/
theorem munUnion : (RTheory.withDestructors (NormalizedEquationalTheory.rtheory XM) destructors
    (NormalizedEquationalTheory.composable XM) disjoint).UnionAt Fun.mun :=
  RTheory.withDestructors_unionAt _ destructors _ disjoint
    (NormalizedEquationalTheory.leafUnion_unionAt XM Fun.mun rfl)

/-- The constructors off xor's symbols keep their roots off its layer. -/
theorem roots : registry.theory.OffLayerRoots inT :=
  RTheory.withDestructors_offLayerRoots _ destructors _ disjoint _ (by decide +kernel)

/-! ## Normal deduction's requirements -/

/-- xor's facts. -/
theorem xorFacts : Xor.PatternLocal registry Fun.xor Fun.zero inT :=
  .ofCheck xorCarrier ok ⟨_, _, _, _, split⟩ rfl rfl roots rfl rfl

/-- xor's slice. -/
def slice : Slice registry [] := Xor.slice xorFacts []

/-- `mun`, as a union symbol of the requirements. -/
theorem munFacts : NormalDeduction.UnionFacts registry inT Fun.mun where
  isConstructor := by decide
  binary := rfl
  offTheory := by decide
  deconstruct := by decide +kernel
  roots := RTheory.withDestructors_unionRoots _ destructors _ disjoint (by decide +kernel) _
  carrier := munUnion.carrier

/-- **Normal deduction's requirements**, with xor's slice and the union symbol `mun`. -/
def requirements : NormalDeduction.Requirements registry where
  deduction := slice.tests
  split := ⟨_, _, _, _, split⟩
  ok := ok
  layer := layer
  roots := roots
  unions := [Fun.mun]
  unions_sound u hu := by
    rw [List.mem_singleton.mp hu]
    exact munFacts
  readers := readers
  notFollows := List.all_eq_true.mpr fun p hp => by
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := slice.notFollows p hp
    simp [h₁, h₂, h₃, h₄]
  onLayer := slice.onLayer
  closure := slice.closure.toClosure roots.offLayer
  commutative := slice.commutative
  patterns := slice.patterns

/-! ## A trace whose elimination uses the union's block -/

/-- A positional valuation. -/
def vals (ts : List S.GTerm) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- The names of the rules of a trace's steps. -/
def names (dt : GDetailedTrace S) : List String := dt.map (·.lawfulRule.rule.name)

def nf (t : S.GTerm) : S.GTerm := registry.theory.normTerm t
def a : S.GTerm := .fresh 0
def b : S.GTerm := .fresh 1
def c : S.GTerm := .fresh 2
def k : S.GTerm := .fresh 3
def ac : S.GTerm := nf (.func Fun.mun [a, c])
def ab : S.GTerm := nf (.func Fun.mun [a, b])
def w : S.GTerm := nf (.func Fun.mun [ac, b])
def wk : S.GTerm := nf (.func Fun.xor [w, k])

/-- **The old run**: it receives `~a ++ ~c`, `~b` and `~k`, builds the union `w = ~a ++ ~b ++ ~c`
and `w ⊕ ~k`, deconstructs the single name `~k` with the key `w ⊕ ~k` (`d_xor_0`, which normal
deduction does not admit) to `KD w`, takes `~a ++ ~b` out of it (`d_mun`) and sends it. -/
def run : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [a]), (TextbookAttacker.fr S, vals [b]),
   (TextbookAttacker.fr S, vals [c]), (TextbookAttacker.fr S, vals [k]),
   (leak, vals [a, b, c, k]),
   (AttackerRules.irecv S, vals [ac]), (AttackerRules.irecv S, vals [b]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [ac]), (AttackerRules.coerce S, vals [b]),
   (AttackerRules.kuApply S Fun.mun (by decide), vals [ac, b]),
   (AttackerRules.coerce S, vals [k]),
   (AttackerRules.kuApply S Fun.xor (by decide), vals [w, k]),
   (AttackerRules.kdTheory S Fun.xor 0 (by decide), vals [k, wk]),
   (AttackerRules.kdUnion S Fun.mun (by decide) (by decide), vals [ab, c]),
   (AttackerRules.coerce S, vals [ab]),
   (AttackerRules.isend S, vals [ab])]

example : (registry.replayFrom initialState run).isSome = true := by decide +kernel

example : ¬ normalDeduction (Theories.Xor.localTests Fun.xor Fun.zero) run := by decide +kernel

/-- xor's block, as a function. -/
def block : GDetailedTrace S → S.FunSym → List S.GTerm → GDetailedTrace S :=
  Theories.Xor.closureBlock registry (xr := Fun.xor) (zr := Fun.zero) ⟨by decide, by decide⟩

/-- The elimination with xor's block and the union symbol `mun`. -/
def eliminate (dt : GDetailedTrace S) : GDetailedTrace S :=
  NormalDeduction.eliminateWith registry inT [Fun.mun] block dt

/-- **The union's block answers `d_mun`.**  The deconstruction of `~k` goes: the new run knows `w`
by construction.  Where the old run took `~a ++ ~b` out of `KD w`, the new run takes `~a` out of
the received `~a ++ ~c` (`d_mun`), coerces it and builds `~a ++ ~b` (`ku_mun`); `~b` it knows.
The `coerce` of `~a ++ ~b` goes. -/
example : names (eliminate run) =
    ["fr", "fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "coerce", "coerce", "ku_mun",
      "coerce", "ku_xor", "d_mun", "coerce", "ku_mun", "isend"] := by decide +kernel

example : (registry.replayFrom initialState (eliminate run)).isSome = true ∧
    (eliminate run).kuFreeLabels = run.kuFreeLabels ∧
    normalDeduction (Theories.Xor.localTests Fun.xor Fun.zero) (eliminate run) := by
  decide +kernel

/-! ## The theorems, from the requirements -/

theorem run_valid : registry.ValidTrace run :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- xor's block is the closure the requirements state. -/
theorem block_spec : TheoryClosure.Spec registry requirements.deduction block :=
  xorFacts.toLocal.closureBlock_localSpec (.refl _) (.self roots.offLayer)

/-- The elimination is valid, meets the criterion, and keeps the labels that are no `KU`
actions. -/
example : registry.ValidTrace (eliminate run) ∧
    normalDeduction requirements.deduction (eliminate run) ∧
    (eliminate run).kuFreeLabels = run.kuFreeLabels :=
  ⟨NormalDeduction.eliminateWith_valid requirements block_spec run_valid,
    NormalDeduction.eliminateWith_criterion requirements block_spec run_valid.1,
    NormalDeduction.kuFreeLabels_eliminateWith requirements block_spec run_valid.1⟩

end Tamalean.Test.Redundancy.UnionAnswer
